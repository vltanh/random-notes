"""Independent log-space JC69 pruning, including fixed jplace coordinates."""

from dataclasses import dataclass, replace
from math import exp, expm1, frexp, fsum, ldexp, log
import re


STATES = range(4)
NINF = float("-inf")
LENGTH = 0.01
SITES = 16
SIZES = (128, 256, 512, 1024, 2048, 4096)
# pplacer-compatible GSL discrete_gamma values from gPlace 0.1.2.
RATES = {
    "cat": (1.0,),
    "gamma-0.05": (0.0, 1.0616908566468416e-6, 0.00529932389425158, 3.9946996144148916),
    "gamma-0.1": (5.265192584410099e-7, 0.0010780892961217874, 0.09375337615817453,
                  3.905168008026445),
    "gamma-1": (0.13695378264465716, 0.47675185623545147, 0.9999999999999986,
                2.3862943611198926),
}


@dataclass(frozen=True)
class Node:
    tip: str | None = None
    children: tuple = ()
    length: float = LENGTH
    edge: int | None = None


def make_tree(count):
    def arm(start, stop):
        if stop == start + 1:
            return Node(tip=f"T{start}")
        cut = (start + stop) // 2
        return Node(children=(arm(start, cut), arm(cut, stop)))

    bounds = (0, count // 3, 2 * count // 3, count)
    return Node(children=tuple(arm(a, b) for a, b in zip(bounds, bounds[1:])), length=0)


def newick(node, root=True):
    name = node.tip or "(" + ",".join(newick(child, False) for child in node.children) + ")"
    return name + (";" if root else f":{node.length}")


def parse_fixture_jplace(tree):
    """Read the unquoted, comment-free, numbered Newick used by the fixture."""
    tokens = re.findall(r"[^():{},;\s]+|[():{},;]", tree)
    it = iter(tokens)
    current = next(it)

    def consume(expected=None):
        nonlocal current
        value = current
        if expected is not None and value != expected:
            raise ValueError(f"Expected {expected!r}, got {value!r}")
        current = next(it, None)
        return value

    def visit():
        tip = None
        children = []
        if current == "(":
            consume("(")
            children.append(visit())
            while current == ",":
                consume(",")
                children.append(visit())
            consume(")")
        else:
            tip = consume()
        length = 0.0
        if current == ":":
            consume(":")
            length = float(consume())
        edge = None
        if current == "{":
            consume("{")
            edge = int(consume())
            consume("}")
        return Node(tip=tip, children=tuple(children), length=length, edge=edge)

    root = visit()
    consume(";")
    if current is not None:
        raise ValueError("Extra tokens after tree")
    return root


def attach(root, edge, distal, pendant):
    """Split a non-root edge at distance distal from its descendant."""
    def visit(node):
        if node.edge == edge:
            if not 0 <= distal <= node.length or pendant < 0:
                raise ValueError("Placement is outside its branch")
            return Node(children=(replace(node, length=distal), Node(tip="query", length=pendant)),
                        length=node.length - distal)
        return replace(node, children=tuple(visit(child) for child in node.children)) if node.children else node

    if root.edge == edge:
        raise ValueError("The fixture excludes virtual-root placements")
    return visit(root)


def log_sum_exp(values):
    values = tuple(values)
    high = max(values)
    if high == NINF:
        return high
    return high + log(fsum(exp(value - high) for value in values))


def transition(rate, length):
    off = -expm1(-4 * rate * length / 3) / 4
    return (log(1 - 3 * off), log(off) if off else NINF)


def base(tip, site):
    return (site + (0 if tip == "query" else int(tip[1:]))) % 4


def likelihood(root, rates):
    # The 16 sites are global alphabet permutations under uniform JC69.
    state0 = 0
    category_score = []

    for rate in rates:
        matrices = {}

        def visit(node):
            if not node.children:
                return tuple(0.0 if a == base(node.tip, state0) else NINF for a in STATES)
            messages = []
            for child in node.children:
                if child.length not in matrices:
                    matrices[child.length] = transition(rate, child.length)
                same, diff = matrices[child.length]
                lv = visit(child)
                messages.append([
                    log_sum_exp(lv[b] + (same if a == b else diff) for b in STATES)
                    for a in STATES
                ])
            return tuple(sum(message[a] for message in messages) for a in STATES)

        category_score.append(log_sum_exp(visit(root)) - log(4))

    return SITES * (log_sum_exp(category_score) - log(len(rates)))


def pull(values, exponent, threshold=-50, skip_zero=False):
    """Scalar-per-category instance of the shared-exponent operation."""
    candidates = [frexp(x)[1] for x in values if x or not skip_zero]
    if not candidates or max(candidates) >= threshold:
        return values, exponent
    shift = max(candidates)
    return tuple(ldexp(value, -shift) for value in values), exponent + shift
