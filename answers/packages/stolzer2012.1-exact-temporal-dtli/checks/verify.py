"""Ranked optimization for the Stolzer et al. DTLI chart and exact replay."""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import product
from hashlib import sha256
from math import inf
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory


class Tree:
    def __init__(self, root, children):
        self.root = root
        self.children = children
        self.parent = {v: u for u, kids in children.items() for v in kids}
        self.anc = {v: self.ancestors(v) for v in children}
        self.postorder = sorted(children, key=lambda x: -len(self.anc[x]))
        self.internals = tuple(v for v in reversed(self.postorder) if children[v])

    @classmethod
    def from_tuple(cls, shape):
        children = {}
        def walk(obj):
            i = len(children)
            children[i] = tuple()
            if isinstance(obj, tuple):
                children[i] = tuple(walk(sub) for sub in obj)
            else:
                labels[i] = obj
            return i
        labels = {}
        root = walk(shape)
        tree = cls(root, children)
        tree.labels = labels
        tree.id = {label: i for i, label in labels.items()}
        return tree

    def ancestors(self, node):
        answer = [node]
        while answer[-1] in self.parent:
            answer.append(self.parent[answer[-1]])
        return tuple(answer)

    def lca(self, a, b):
        return next(v for v in self.anc[a] if v in self.anc[b])

    def incomparable(self, a, b):
        return a not in self.anc[b] and b not in self.anc[a]

    def ranks(self, active=None):
        internal = set(self.internals if active is None else active)
        def extend(prefix, remaining):
            if not remaining:
                k = len(prefix)
                rank = {v: i for i, v in enumerate(prefix)}
                rank.update({v: k for v in self.labels})
                yield rank
            for v in sorted(remaining):
                if not (remaining & set(self.anc[v][1:])):
                    yield from extend(prefix + [v], remaining - {v})
        yield from extend([], internal)


@dataclass(frozen=True)
class Transition:
    left: tuple
    right: tuple
    kind: str
    losses: int
    moves: tuple


class Reconciliation:
    def __init__(self, species, gene, costs):
        self.s = Tree.from_tuple(species)
        self.g = Tree.from_tuple(gene)
        self.costs = costs
        self.table = self.build()
        self.top = tuple((self.g.root, state) for state in self.table[self.g.root])
        self.active = self.active_internal_species()

    def active_internal_species(self):
        nodes = set()
        for states in self.table.values():
            for rows in states.values():
                for row in rows:
                    if row is None:
                        continue
                    for _, donor, recipient in row.moves:
                        nodes.update((donor, recipient, self.s.parent[donor], self.s.parent[recipient]))
        return nodes.intersection(self.s.internals)

    def build(self):
        S, G = self.s, self.g
        table = {}
        for g in G.postorder:
            if g in G.labels:
                leaf = S.id[G.labels[g]]
                table[g] = {(leaf, frozenset([leaf])): [None]}
                continue
            left, right = G.children[g]
            table[g] = {}
            for ((u, Wu), (v, Wv)) in product(table[left], table[right]):
                ln = (left, (u, Wu))
                rn = (right, (v, Wv))
                lca = S.lca(u, v)
                Nu = self.climb(lca, u, Wu)
                Nv = self.climb(lca, v, Wv)
                kind = 'D' if Nu & Nv else 'S' if S.incomparable(u, v) else 'C'
                W = Nu | Nv
                loss = self.losses(lca, W, kind, u, Wu, Nu) + self.losses(lca, W, kind, v, Wv, Nv)
                table[g].setdefault((lca, W), []).append(Transition(ln, rn, kind, loss, ()))
                if S.incomparable(u, v) or (u == v and not Wu & Wv):
                    for head, Wh, other, Wo in [(u, Wu, v, Wv), (v, Wv, u, Wu)]:
                        moves = ((g, head, other),) if S.incomparable(head, other) else ()
                        loss = self.losses(head, Wh, 'T', other, Wo, Wo)
                        table[g].setdefault((head, Wh), []).append(Transition(ln, rn, 'T', loss, moves))
        return table

    def climb(self, target, source, child_set):
        if source == target:
            return child_set
        upward = self.s.anc[source]
        return frozenset([upward[upward.index(target)-1]])

    def losses(self, head, W, kind, child, Wc, Nc):
        S = self.s
        count = len(set(S.children[child]) - Wc) if child != head else 0
        if head in S.anc[child]:
            between = S.anc[child][1:S.anc[child].index(head)]
            count += sum(len(S.children[x]) - 1 for x in between)
        if kind == 'D':
            count += len(W - Nc)
        return count

    def weight(self, row):
        if row is None:
            return 0
        delta, lam, tau = self.costs
        return (delta if row.kind == 'D' else tau if row.kind == 'T' else 0) + lam * row.losses

    def chart_optimum(self, rank=None):
        S = self.s
        @cache
        def rec(node, bound):
            g, state = node
            best = inf, (), ()
            for row in self.table[g][state]:
                if row is None:
                    best = min(best, (0, (), ()))
                    continue
                next_bound = bound
                if rank is not None:
                    windows = [
                        (max(rank[S.parent[d]], rank[S.parent[r]]), min(rank[d], rank[r]))
                        for _, d, r in row.moves
                    ]
                    if any(max(low, bound) >= high for low, high in windows):
                        continue
                    next_bound = max([bound] + [low for low, _ in windows])
                left, lm, lc = rec(row.left, next_bound)
                right, rm, rc = rec(row.right, next_bound)
                mapping, subset = state
                chosen = ((g, mapping, row.kind, tuple(sorted(subset)), row.losses),)
                candidate = self.weight(row) + left + right, row.moves + lm + rm, chosen + lc + rc
                best = min(best, candidate)
            return best
        return min(rec(root, -1) for root in self.top)

    def exact(self):
        return min(self.chart_optimum(rank) for rank in self.s.ranks(self.active))

    def timing_edges(self, transfers):
        P, anc = self.s.parent, self.s.anc
        edges = {(p, v) for v, p in P.items()}
        for g, d, r in transfers:
            edges.update((p, r) for p in anc[d][1:])
            edges.update((p, d) for p in anc[r][1:])
            for h, u, v in transfers:
                if g in self.g.anc[h]:
                    edges.update(product((P[d], P[r]), (u, v)))
        return edges

    def is_feasible(self, transfers):
        edges = self.timing_edges(transfers)
        remaining = set(self.s.children)
        while remaining:
            nextv = remaining - {b for a, b in edges if a in remaining}
            if not nextv:
                return False
            remaining -= nextv
        return True

    def exhaustive(self, max_cost=inf):
        @cache
        def all_histories(node):
            g, state = node
            answers = Counter()
            for row in self.table[g][state]:
                if row is None:
                    answers[0, ()] += 1
                    continue
                bound = self.weight(row)
                for left, right in product(all_histories(row.left).items(), all_histories(row.right).items()):
                    (left_cost, left_moves), left_count = left
                    (right_cost, right_moves), right_count = right
                    cost = left_cost + right_cost + bound
                    if cost <= max_cost:
                        answers[cost, row.moves + left_moves + right_moves] += left_count * right_count
            return answers
        all_r = sum((all_histories(root) for root in self.top), Counter())
        return all_r


def random_shape(rng, leaves, multifurcations=False):
    queue = list(leaves)
    while len(queue) > 1:
        take = 3 if multifurcations and len(queue)>2 and rng.random()<0.24 else 2
        kids = []
        for _ in range(take):
            kids.append(queue.pop(rng.randrange(len(queue))))
        queue.append(tuple(kids))
    return queue[0]


BINARY = (
    ("A", ("B", ("C", "D"))),
    ((("D", "A"), (("B", "B"), ("C", ("D", "A")))), "D"),
    (5, 3, 3),
)
POLYTOMY = (
    (("E", "C", "A"), ("B", "D")),
    (("C", ("D", (("B", (("E", "E"), "D")), "A"))), "C"),
    (4, 3, 3),
)
CONTROL = (
    (("A", "B"), ("C", "D")),
    (("B", ("A", "D")), (("D", "C"), "A")),
    (4, 3, 3),
)


def checked_histogram(reconciliation, max_cost=inf):
    histogram = Counter()
    for (cost, moves), multiplicity in reconciliation.exhaustive(max_cost).items():
        histogram[cost, reconciliation.is_feasible(moves)] += multiplicity
    return histogram


def check_examples():
    for fixture, lower, optimum, opt_count, feasible_count in [
            (BINARY, 17, 20, 2, 6),
            (POLYTOMY, 16, 19, 1, 9),
            (CONTROL, 6, 6, 1, 1)]:
        reconciliation = Reconciliation(*fixture)
        unrestricted, _, _ = reconciliation.chart_optimum()
        feasible, moves, chosen = reconciliation.exact()
        histogram = checked_histogram(reconciliation, optimum)
        assert unrestricted == lower == min(cost for cost, ok in histogram)
        assert feasible == optimum == min(cost for cost, ok in histogram if ok)
        assert sum(histogram[lower, ok] for ok in (False, True)) == opt_count
        assert histogram[optimum, True] == feasible_count
        assert reconciliation.is_feasible(moves)
        assert len(chosen) == len(reconciliation.g.internals)
        if lower < optimum:
            assert histogram[lower, True] == 0
        print(f"Fixture: unrestricted {lower} ({opt_count} histories), "
              f"feasible {optimum} ({feasible_count} histories).")


def check_rank_equivalence():
    rng = Random(4541)
    dp_comparisons = 0
    history_classes = 0
    for _ in range(120):
        labels = tuple("ABCDE")[:rng.randrange(3, 6)]
        species = random_shape(rng, labels, multifurcations=True)
        gene = random_shape(rng, list(labels) + rng.choices(labels, k=rng.randrange(3)))
        costs = tuple(rng.randrange(1, 9) for _ in range(3))
        model = Reconciliation(species, gene, costs)
        histogram = checked_histogram(model)
        history_classes += sum(histogram.values())
        oracle = min(cost for cost, ok in histogram if ok)
        computed, moves, _ = model.exact()
        assert computed == oracle and model.is_feasible(moves)
        assert model.exact() == min(model.chart_optimum(order) for order in model.s.ranks())
        dp_comparisons += 1
    print(f"Exact comparisons: {dp_comparisons} ranked DPs against {history_classes} traced histories.")


def newick(shape, counters=None):
    if isinstance(shape, tuple):
        return "(" + ",".join(newick(child, counters) for child in shape) + ")"
    if counters is None:
        return shape
    counters[shape] += 1
    return f"{shape}_{counters[shape]}"


def check_native(java, jar):
    jar = Path(jar).resolve()
    assert sha256(jar.read_bytes()).hexdigest() == "95523cd026d9116ef84c4ceea3e6bbaf1cf37d87a0b6f77089386008c2260eb7"
    with TemporaryDirectory(prefix="notung-synthetic-") as directory:
        parent = Path(directory)
        for i, (fixture, count) in enumerate([(BINARY, 2), (POLYTOMY, 1), (CONTROL, 1)]):
            work = parent / str(i)
            work.mkdir()
            species, gene, (dup, loss, trans) = fixture
            (work / "species.nwk").write_text(newick(species) + ";\n")
            (work / "gene.nwk").write_text(newick(gene, Counter()) + ";\n")
            result = run(
                [java, "-Djava.awt.headless=true", "-jar", str(jar), "gene.nwk", "-s", "species.nwk",
                 "--reconcile", "--infertransfers", "true", "--costdup", str(dup), "--costloss", str(loss),
                 "--costtrans", str(trans), "--speciestag", "prefix", "--outputdir", ".", "--multsols", "40"],
                cwd=work, capture_output=True, text=True,
            )
            output = result.stdout + result.stderr
            assert f"Candidate optimal solutions: {count}" in output
            assert "Checking for temporal consistency" in output
            if i < 2:
                assert "Index 0 out of bounds for length 0" in output
            else:
                assert "Temporally consistent optimal solutions: 1" in output
                assert "0 duplications, 2 transfers, and 0 losses; score is 6.0" in output
    print("Pinned Notung 2.9.1.5: two all-infeasible optima sets and one feasible six-cost control.")


if __name__ == "__main__":
    cli = ArgumentParser()
    cli.add_argument("--notung-jar")
    cli.add_argument("--java", default="java")
    options = cli.parse_args()
    check_examples()
    check_rank_equivalence()
    if options.notung_jar:
        check_native(options.java, options.notung_jar)
