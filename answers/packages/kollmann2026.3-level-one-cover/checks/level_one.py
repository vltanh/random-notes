"""Recognize finite orchard covering on rooted binary level-one networks."""
from dataclasses import dataclass

from network import Network, apply, arcs


@dataclass(frozen=True)
class Gall:
    left: tuple
    right: tuple
    hybrid: object

    @property
    def blocks(self):
        return self.left + self.right + (self.hybrid,)


def bridges(net):
    adjacency = {v: set(net.children[v]) | set(net.parents[v]) for v in net.children}
    entered, low, result = {}, {}, set()

    def visit(v, parent):
        entered[v] = low[v] = len(entered)
        for w in adjacency[v] - {parent}:
            if w in entered:
                low[v] = min(low[v], entered[w])
            else:
                visit(w,v)
                low[v] = min(low[v], low[w])
                if low[w] > entered[v]:
                    result.add(frozenset((v,w)))

    visit(net.root,None)
    return result


def decompose(net):
    """A leaf, a binary fork, or a gall with source-to-hybrid side lists."""
    cut = bridges(net)
    cycle_graph = {v: set() for v in net.children}
    for a,b in net.arcs:
        if frozenset((a,b)) not in cut:
            cycle_graph[a].add(b)
            cycle_graph[b].add(a)
    by_source = {}
    unseen = {v for v,w in cycle_graph.items() if w}
    while unseen:
        stack = [unseen.pop()]
        block = set(stack)
        while stack:
            v = stack.pop()
            new = cycle_graph[v] - block
            block.update(new)
            unseen.difference_update(new)
            stack.extend(new)
        if any(len(cycle_graph[v]) != 2 for v in block):
            raise ValueError("network has a non-cycle blob")
        sources = [v for v in block if len(net.children[v] & block) == 2]
        sinks = [v for v in block if not net.children[v] & block]
        if len(sources) != 1 or len(sinks) != 1:
            raise ValueError("cycle does not have one source and one hybrid")
        s,h = sources[0],sinks[0]
        paths = []
        for v in sorted(net.children[s]):
            attachments = []
            while v != h:
                w, = net.children[v] & block
                child, = net.children[v] - block
                attachments.append(child)
                v = w
            paths.append(tuple(attachments))
        hybrid_child, = net.children[h]
        by_source[s] = paths[0], paths[1], hybrid_child

    def visit(v):
        if v in by_source:
            left,right,h = by_source[v]
            return Gall(tuple(map(visit,left)),tuple(map(visit,right)),visit(h))
        if not net.children[v]:
            return v
        if len(net.children[v]) != 2:
            raise ValueError("unsupported vertex outside a cycle")
        return tuple(visit(w) for w in sorted(net.children[v]))

    return visit(net.root)


def labels(spec):
    if isinstance(spec,str):
        return {spec}
    blocks = spec.blocks if isinstance(spec,Gall) else spec
    return set().union(*(labels(b) for b in blocks))


def to_network(spec):
    used = labels(spec)
    children = {}
    counter = 0

    def fresh():
        nonlocal counter
        while f"@{counter}" in used:
            counter += 1
        label = f"@{counter}"
        counter += 1
        return label

    def build(node):
        if isinstance(node,str):
            return node
        r = fresh()
        if isinstance(node,Gall):
            h = fresh()
            children[h] = [build(node.hybrid)]
            ends = []
            for arm in (node.left,node.right):
                p = h
                for side in reversed(arm):
                    v = fresh()
                    children[v] = [build(side),p]
                    p = v
                ends.append(p)
            children[r] = ends
        else:
            a,b = node
            children[r] = [build(a),build(b)]
        return r

    root = build(spec)
    return arcs(root,children)


def obstruction(spec):
    """Find the three leaves of an uncovered displayed rooted triplet."""
    if isinstance(spec,str):
        return None
    if isinstance(spec,Gall):
        if min(len(spec.left),len(spec.right)) == 0:
            arm = spec.left or spec.right
            if len(arm) >= 3:
                return (min(labels(arm[0])), (min(labels(arm[1])), min(labels(spec.hybrid))))
        blocks = spec.blocks
    else:
        blocks = spec
    for block in blocks:
        witness = obstruction(block)
        if witness is not None:
            return witness
    return None


def finite_cover(net):
    return obstruction(decompose(net)) is None


def resolve_tree(tree, target):
    """A full sequence for a tree, with an agreed survivor if target exists."""
    if target is not None and target.tree_key() != next(tree.restrictions(target.leaves)).tree_key():
        raise ValueError("target is not a subtree of the current tree")
    survivor = min(tree.leaves if target is None else target.leaves)
    target_labels = set() if target is None else set(target.leaves)
    sequence = []
    while len(tree.leaves) > 1:
        pick = next((x,y) for x,y in tree.pairs
                    if x != survivor and (x not in target_labels or y in target_labels))
        sequence.append(pick)
        tree = tree.pick(pick)
        target_labels.discard(pick[0])
    return sequence, survivor


def reduce_together(spec, target):
    """Construct one minimal sequence and an agreed survivor.

    The target must be a displayed binary tree in a finite-cover network.
    """
    if obstruction(spec) is not None:
        raise ValueError("need a network with finite covering number")

    def visit(node, local_target):
        if isinstance(node,str):
            return [], node
        blocks = node.blocks if isinstance(node,Gall) else node
        representatives, sequence = [], []
        for block in blocks:
            retained = frozenset() if local_target is None else local_target.leaves & labels(block)
            core = next(local_target.restrictions(retained)) if retained else None
            moves, surviving = visit(block,core)
            sequence.extend(moves)
            representatives.append(surviving)
        reduced_target = None if local_target is None else apply(local_target,sequence)
        if not isinstance(node,Gall):
            skeleton = to_network(tuple(representatives))
        else:
            cut_left = len(node.left)
            skeleton = to_network(Gall(tuple(representatives[:cut_left]),
                                       tuple(representatives[cut_left:-1]),representatives[-1]))
            chosen = None
            child = representatives[-1]
            for pick in skeleton.pairs:
                if pick[0] != child:
                    continue
                tree = skeleton.pick(pick)
                retained = None if reduced_target is None else reduced_target.pick(pick)
                if retained is None or retained.tree_key() == next(tree.restrictions(retained.leaves)).tree_key():
                    chosen = pick,tree,retained
                    break
            if chosen is None:
                raise ValueError("no matching local display for target")
            pick,skeleton,reduced_target = chosen
            sequence.append(pick)
        moves, surviving = resolve_tree(skeleton,reduced_target)
        sequence.extend(moves)
        return sequence,surviving

    return visit(spec,target)
