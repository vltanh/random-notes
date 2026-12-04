"""Exhaustively compare scores and witnesses with independently resolved trees."""
from functools import cache
from itertools import product
from pathlib import Path
import json
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from strong_duplications import SpeciesIndex, profile_score, score_locus


@cache
def binarizations(items):
    if len(items) == 1:
        return (items[0],)
    results = []
    for mask in range(1, 2**len(items)-1, 2):
        left = tuple(item for i, item in enumerate(items) if mask & (1 << i))
        right = tuple(item for i, item in enumerate(items) if not mask & (1 << i))
        results.extend(product(binarizations(left), binarizations(right)))
    return tuple(results)


@cache
def refinements(tree):
    if isinstance(tree, str):
        return (tree,)
    return tuple(out for roots in product(*(refinements(x) for x in tree))
                 for out in binarizations(roots))


def clades(tree):
    if isinstance(tree, str):
        s = frozenset({tree})
        return s, {s}
    parts = [clades(x) for x in tree]
    s = frozenset().union(*(component for component, _ in parts))
    return s, {s}.union(*(sets for _, sets in parts))


def old_score(tree, mapping, species_clusters):
    """Literal Sanderson marking rule; uses descendant sets instead of indexed LCAs."""
    if isinstance(tree, str):
        return frozenset({mapping[tree]}), False, 0
    left, right = (old_score(child, mapping, species_clusters) for child in tree)
    lset, lmarked, lscore = left
    rset, rmarked, rscore = right
    mapped = min((c for c in species_clusters if c >= lset | rset), key=len)
    a = min((c for c in species_clusters if c >= lset), key=len)
    b = min((c for c in species_clusters if c >= rset), key=len)
    duplication = mapped in (a, b)
    return lset | rset, lmarked or rmarked or not duplication, (
        lscore + rscore + int(duplication and (lmarked or rmarked))
    )


def verify_one(species, gene, mapping, index):
    cluster_set = clades(species)[1]
    attainable = {old_score(t, mapping, cluster_set)[2] for t in refinements(gene)}
    score, maximum, witness = score_locus(index, gene, mapping)
    assert attainable == set(range(score, maximum+1))
    assert old_score(witness, mapping, cluster_set)[2] == score
    assert clades(gene)[1] <= clades(witness)[1]
    return len(refinements(gene))


def main():
    cases = completions = 0
    for species in (("A", ("B", "C")), (("A", "B"), ("C", "D"))):
        index = SpeciesIndex(species)
        species_labels = tuple(index.leaves)
        for n in range(2, 6):
            labels = tuple(map(str, range(n)))
            genes = [labels]
            if n >= 4:
                genes.extend(((labels[:2], *labels[2:]), (labels[:3], *labels[3:])))
            for i, states in enumerate(product(species_labels, repeat=n)):
                if n == 5 and i % 3:
                    continue
                mapping = dict(zip(labels, states, strict=True))
                for gene in genes:
                    completions += verify_one(species, gene, mapping, index)
                    cases += 1
    one = SpeciesIndex("A")
    assert score_locus(one, "x", {"x": "A"}) == (0, 0, "x")
    assert score_locus(one, ("x", "y", "z"), {s: "A" for s in "xyz"})[:2] == (0, 0)
    large = [f"sample{i}" for i in range(20000)]
    large_map = {s: "A" if i % 2 else "B" for i, s in enumerate(large)}
    assert score_locus(SpeciesIndex(("A", "B")), large, large_map)[:2] == (0, 19998)
    example = Path(__file__).with_name("example.json")
    contents = json.loads(example.read_text())
    expected = profile_score(contents)
    assert expected["score"] == "1/2"
    assert expected["maximum"] == "4"
    output = subprocess.check_output([sys.executable,
      str(Path(__file__).resolve().parents[1]/"src/strong_duplications.py"), str(example)])
    assert json.loads(output)["score"] == expected["score"]
    print(f"Passed {cases} soft loci and {completions} literal binary completions, including the CLI.")


if __name__ == "__main__":
    main()
