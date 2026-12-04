"""Exact MP-EST ancestor-pair bins, using sweeps or indexed virtual trees."""

from bisect import bisect_left
from collections import defaultdict

from index import Wavelet


def levels(species):
    for paired, kids in enumerate(species.children):
        if paired and kids:
            a, b = kids
            yield paired, species.lo[a], species.lo[b], species.hi[b]


def prefix(values):
    sums = [0]
    for value in values:
        sums.append(sums[-1] + value)
    return sums


def sweep(species, genes):
    ranks = {label: i for i, label in enumerate(species.leaves)}
    encoded = [[ranks[label] if label is not None else None for label in g.label]
               for g in genes]
    for paired, low, middle, high in levels(species):
        concordance = [0] * len(ranks)
        totals = [0] * len(ranks)
        for gene, labels in zip(genes, encoded):
            a = [0] * len(gene.children)
            b = a.copy()
            upper = a.copy()
            for u in range(len(gene.children) - 1, -1, -1):
                if gene.children[u]:
                    x, y = gene.children[u]
                    a[u], b[u] = a[x] + a[y], b[x] + b[y]
                else:
                    a[u] = int(low <= labels[u] < middle)
                    b[u] = int(middle <= labels[u] < high)
            all_pairs = a[0] * b[0]
            for u, kids in enumerate(gene.children):
                if kids:
                    x, y = kids
                    upper[x] = upper[u] + a[y]*b[y]
                    upper[y] = upper[u] + a[x]*b[x]
                else:
                    rank = labels[u]
                    totals[rank] += all_pairs
                    concordance[rank] += upper[u]
        matching = prefix(concordance)
        available = prefix(totals)
        for ancestor, sector in species.sectors(paired):
            lo, hi = species.lo[sector], species.hi[sector]
            yield paired, ancestor, matching[hi]-matching[lo], available[hi]-available[lo]


def virtual_regions(gene, marks_a, marks_b):
    """Each returned interval difference has one common pair weight."""
    marked = sorted(marks_a | marks_b)
    nodes = sorted({0, *marked, *(gene.lca(a, b) for a, b in zip(marked, marked[1:]))})
    stack = []
    parent = {}
    for u in nodes:
        while stack and u >= gene.end[stack[-1]]:
            stack.pop()
        if stack:
            parent[u] = stack[-1]
        stack.append(u)
    a = dict.fromkeys(nodes, 0)
    b = a.copy()
    for u in marks_a:
        a[u] = 1
    for u in marks_b:
        b[u] = 1
    for u in reversed(nodes[1:]):
        parent_node = parent[u]
        a[parent_node] += a[u]
        b[parent_node] += b[u]
        pairs = a[u] * b[u]
        if pairs:
            yield parent_node, u, pairs


def indexed(species, genes):
    ranks = {name: rank for rank, name in enumerate(species.leaves)}
    eligible = defaultdict(list)
    for gene in genes:
        ordered = sorted(gene.leaves, key=ranks.__getitem__)
        species_nodes = [species.node_by_name[name] for name in ordered]
        branching = {species.lca(a, b) for a, b in zip(species_nodes, species_nodes[1:])}
        mask_ranks = [ranks[name] for name in ordered]
        matrix = Wavelet([ranks[name] for name in gene.leaves])
        gene_data = gene, matrix, ordered, mask_ranks
        for paired in branching - {0}:
            eligible[paired].append(gene_data)
    for paired, low, middle, high in levels(species):
        sectors = list(species.sectors(paired))
        matching = [0] * len(sectors)
        totals = [0] * len(sectors)
        for gene, matrix, ordered, mask_ranks in eligible.get(paired, ()):
            ids = gene.node_by_name
            start = bisect_left(mask_ranks, low)
            split = bisect_left(mask_ranks, middle)
            stop = bisect_left(mask_ranks, high)
            marks_a = {ids[s] for s in ordered[start:split]}
            marks_b = {ids[s] for s in ordered[split:stop]}
            pairs = len(marks_a) * len(marks_b)
            regions = list(virtual_regions(gene, marks_a, marks_b))
            for i, (_, sector) in enumerate(sectors):
                lo, hi = species.lo[sector], species.hi[sector]
                totals[i] += pairs * matrix.rectangle(0, len(gene.leaves), lo, hi)
                for parent, child, weight in regions:
                    upper = matrix.rectangle(gene.lo[parent], gene.hi[parent], lo, hi)
                    lower = matrix.rectangle(gene.lo[child], gene.hi[child], lo, hi)
                    matching[i] += weight * (upper - lower)
        for i, (ancestor, _) in enumerate(sectors):
            yield paired, ancestor, matching[i], totals[i]
