"""Independent exact bins, likelihood and gradient checks for the MP-EST transfer."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
from math import exp, isclose, log
from pathlib import Path
from random import Random
import re
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from index import Tree, Wavelet
from likelihood import fit, value_gradient
from profiles import indexed, sweep


def ancestors(tree, u):
    while u >= 0:
        yield u
        u = tree.parent[u]


def ancestor(tree, nodes):
    first, *rest = nodes
    paths = [set(ancestors(tree, u)) for u in rest]
    return next(u for u in ancestors(tree, first) if all(u in p for p in paths))


def triple(tree, names):
    nodes = {name: tree.node_by_name[name] for name in names}
    upper = ancestor(tree, tuple(nodes.values()))
    pair, lower = next((pair, lower) for pair in combinations(nodes, 2)
                       if (lower := ancestor(tree, tuple(nodes[x] for x in pair))) != upper)
    return frozenset(pair), (lower, upper)


def direct(species, genes, lengths):
    rows = defaultdict(lambda: [0, 0])
    total = 0.0
    for names in combinations(species.leaves, 3):
        desired, (lower, upper) = triple(species, names)
        time = 0.0
        for u in ancestors(species, lower):
            if u == upper:
                break
            time += lengths[u]
        chance = exp(-time)/3
        for g in genes:
            if any(name not in g.node_by_name for name in names):
                continue
            match = triple(g, names)[0] == desired
            rows[lower, upper][0] += int(match)
            rows[lower, upper][1] += 1
            total += log(1 - 2*chance if match else chance)
    return rows, total


def random_newick(labels, rng, lengths=False):
    if len(labels) == 1:
        return labels[0]
    left = rng.randrange(1, len(labels))
    tree = "(" + random_newick(labels[:left], rng, lengths) + "," + random_newick(
        labels[left:], rng, lengths) + ")"
    return tree + (f":{rng.uniform(0.05, 3.0):.8f}" if lengths else "")


def checks():
    result = Counter()
    rng = Random(53)
    for length in (1, 3, 15, 64, 139, 257):
        layout = [rng.randrange(length + 33) for _ in range(length)]
        matrix = Wavelet(layout)
        for _ in range(200):
            lo, hi = sorted(rng.choices(range(length + 1), k=2))
            a, b = sorted(rng.choices(range(length + 35), k=2))
            assert matrix.rectangle(lo, hi, a, b) == sum(a <= x < b for x in layout[lo:hi])
            result["rectangles"] += 1

    for n in range(3, 12):
        labels = tuple(f"t{i}" for i in range(n))
        for _ in range(18):
            species = Tree(random_newick(rng.sample(labels, n), rng, True))
            genes = [Tree(random_newick(rng.sample(labels, rng.randrange(2, n+1)), rng))
                     for _ in range(4)]
            expected, expected_value = direct(species, genes, species.length)
            fast = tuple(indexed(species, genes))
            assert fast == tuple(sweep(species, genes))
            observed = {(x, u):(c, n) for x,u,c,n in fast if n}
            assert observed == {key:tuple(row) for key,row in expected.items()}
            value, gradient = value_gradient(species, fast, species.length)
            assert isclose(value, expected_value, rel_tol=1e-12, abs_tol=1e-12)
            for v in range(1, len(species.children)):
                if species.children[v]:
                    eps = 1e-5
                    plus, minus = species.length.copy(), species.length.copy()
                    plus[v] += eps
                    minus[v] -= eps
                    numeric = (direct(species, genes, plus)[1] - direct(species, genes, minus)[1]) / (2*eps)
                    assert isclose(gradient[v], numeric, rel_tol=1e-6, abs_tol=1e-7)
                    result["branch_gradients"] += 1
            result["species_gene_sets"] += 1
            result["ancestor_bins"] += len(fast)

    species = Tree("((a,b),c);")
    data = [Tree("((a,b),c);")] * 7 + [Tree("((b,c),a);")] * 3
    rows = tuple(indexed(species, data))
    expected_length = -log(0.45)
    out = fit(species, rows, 1e-8, 2000)
    assert out["objective_gap_bound"] <= 1e-8 and isclose(
        out["lengths"][1], expected_length, abs_tol=1e-7)
    out = fit(species, tuple(indexed(species, data[:7])), 1e-8, 2000)
    assert out["increasing_ray_edges"] == [1]
    out = fit(species, tuple(indexed(species, [Tree("(a,b);")])), 1e-8, 2000)
    assert out["objective_gap_bound"] == 0 and out["log_pseudolikelihood_kernel"] == 0
    result["analytic_fits"] += 3

    # HLD ranges on a balanced species tree and a long comb gene tree.
    taxa = tuple(f"x{i}" for i in range(128))

    def balanced(items):
        if len(items) == 1:
            return items[0]
        half = len(items)//2
        return f"({balanced(items[:half])},{balanced(items[half:])})"

    species = Tree(balanced(taxa))
    comb = taxa[0]
    for leaf in reversed(taxa[1:]):
        comb = f"({leaf},{comb})"
    genes = [Tree(comb), Tree(balanced(taxa[::2]))]
    assert tuple(indexed(species, genes)) == tuple(sweep(species, genes))
    result["balanced_species_comb_gene"] += 1
    # Parenthesis depth exceeds Python's standard recursion limit.
    deep = Tree("("*1200 + "z" + "".join(f",z{i})" for i in range(1200)) + ";")
    assert max(deep.depth) == 1200 and len(deep.leaves) == 1201
    result["deep_newick_inputs"] += 1
    return result


def native_run(binary, scratch):
    species = "((((A,B):0.3,C):0.4,D):0.5,E);"
    genes = ["((((A,C),B),D),E);", "(((A,B),(C,D)),E);", "(((A,D),B),E);"]
    syntax = "Begin data;\n dimension ngene=3 ntaxa=5;\n Format tree=rooted outgroup=E;\n matrix\n"
    syntax += "\n".join(f"{taxon} 1 {taxon}" for taxon in "ABCDE")
    syntax += "\n;\nEnd;\nBegin trees;\n" + "\n".join(genes) + "\nEnd;\n"
    with TemporaryDirectory(dir=scratch, prefix="mpest-static.") as temp:
        folder = Path(temp)
        (folder/"data.nex").write_text(syntax)
        (folder/"species.nwk").write_text(species + "\n")
        result = run([str(binary), "-i", "data.nex", "-u", "species.nwk", "-L", "-s", "7"],
                     cwd=folder, check=True, capture_output=True, text=True, timeout=15)
        match = re.search(r"loglikelihood of the species tree is ([\d.eE+-]+)", result.stdout)
        assert match, result.stdout
        printed = float(match[1])
    s = Tree(species)
    mine, _ = value_gradient(s, indexed(s, [Tree(g) for g in genes]), s.length)
    assert isclose(mine, printed, abs_tol=1e-6), (mine, printed)
    return printed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-mpest", type=Path)
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    if args.native_mpest and (args.scratch is None or not args.scratch.is_dir()):
        parser.error("--native-mpest needs an existing --scratch directory")
    answer = dict(checks())
    if args.native_mpest:
        answer["native_fixed_score"] = native_run(args.native_mpest.resolve(), args.scratch)
    print(json.dumps(answer, sort_keys=True, indent=2))
