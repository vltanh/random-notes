"""Check column scores, robust comparisons and the staged guide feedback loop."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from random import Random
from subprocess import check_output
import sys

from refine import alignment, collect_ensemble, column_score, refine, robust_margin

TAXA = ("a", "b", "c", "d")
TREES = {
    "AB": (("a", "b"), ("c", "d")),
    "AC": (("a", "c"), ("b", "d")),
    "AD": (("a", "d"), ("b", "c")),
}


def rows(*sequences):
    return dict(zip(TAXA, sequences))


def independent_quartet_cost(tree, letters):
    observed = dict(zip(TAXA, letters))
    alphabet = sorted(set(letters) - {"-"})
    results = []
    for root, left, right in product(alphabet, repeat=3):
        switches = (left != root) + (right != root)
        for pair, ancestor in zip(tree, (left, right)):
            for leaf in pair:
                if observed[leaf] != "-":
                    switches += observed[leaf] != ancestor
        results.append(switches)
    return min(results)


def check_column_scores():
    count = 0
    for letters in product("ACG-", repeat=4):
        if set(letters) == {"-"}:
            continue
        for tree in TREES.values():
            assert column_score(tree, TAXA, letters) == independent_quartet_cost(tree, letters)
            count += 1
    return count


def check_margins():
    rng = Random(102009)
    comparisons = 0
    for _ in range(600):
        matrices = []
        for _ in range(rng.randint(1, 5)):
            count = rng.randint(1, 4)
            matrices.append({t: tuple(rng.randrange(12) for _ in range(count)) for t in TREES})
        arrangements = list(product(*(range(len(a["AB"])) for a in matrices)))
        for current, challenger in product(TREES, repeat=2):
            expected = min(sum(m[current][i] - m[challenger][i]
                               for m, i in zip(matrices, arrangement))
                           for arrangement in arrangements)
            assert robust_margin(current, challenger, matrices) == expected
            comparisons += 1
        for a, b, c in product(TREES, repeat=3):
            assert robust_margin(a, c, matrices) >= (
                robust_margin(a, b, matrices) + robust_margin(b, c, matrices)
            )
    return comparisons


def fixture():
    core = rows("A", "A", "C", "C")
    medium = rows("AAA", "CCC", "AAA", "CCC")
    shifted = rows("AAA-", "CCC-", "AAA-", "CC-C")
    hard = rows("GGG", "TTT", "GGG", "TTT")
    fully_shifted = rows("GGG-", "TTT-", "GGG-", "-TTT")

    def ensemble(base, *alternatives):
        return {"base": base, "alternatives": alternatives}

    blocks = {
        "medium": {name: ensemble(medium, medium, shifted) for name in TREES},
        "hard": {
            name: ensemble(hard, hard) if name == "AC" else ensemble(hard, fully_shifted)
            for name in TREES
        },
    }
    return {
        "taxa": TAXA,
        "trees": TREES,
        "core": core,
        "blocks": blocks,
        "thresholds": ["1", "1/2"],
    }


def check_feedback():
    data = fixture()
    thresholds = tuple(map(Fraction, data["thresholds"]))
    taxa, trees, core, blocks = (data[k] for k in ("taxa", "trees", "core", "blocks"))
    assert refine(taxa, trees, core, blocks, thresholds[:1])["unadmitted"] == ["hard", "medium"]
    result = refine(taxa, trees, core, blocks, thresholds)
    assert result["initial_guide"] == "AB"
    assert result["guide"] == "AC"
    assert result["unadmitted"] == []
    first, second = result["changes"]
    assert (first["admitted"], first["margins"]["AC"], first["next_guide"]) == (["medium"], 1, "AC")
    assert (second["admitted"], second["guide"]) == (["hard"], "AC")
    assert result["admitted"]["medium"]["column_confidence"] == ["1", "1", "1/2"]
    assert all(m <= 0 for m in result["final_margins"].values())
    path = Path(__file__).with_name("example.json")
    assert json.loads(check_output([sys.executable, str(path.with_name("refine.py")), str(path)])) == result

    # The full base alone favors AC. A supported mask removes this advantage.
    full = rows("AAA", "CCC", "AAA", "CCC")
    shift = rows("AAA-", "CCC-", "AAA-", "-CCC")
    fragile = {"fragile": {t: {"base": full, "alternatives": [full, shift]} for t in TREES}}
    _, evidence = collect_ensemble(taxa, trees, fragile["fragile"]["AB"])
    assert evidence.scores["AB"][0] > evidence.scores["AC"][0]
    result = refine(taxa, trees, core, fragile, (Fraction(1, 2),))
    assert result["guide"] == "AB"
    assert result["final_margins"]["AC"] == -1
    assert result["admitted"]["fragile"]["min_confidence"] == "1/2"

    # A repeated alternative influences confidence while adding no new mask.
    _, triple = collect_ensemble(taxa, trees, {"base": full, "alternatives": [full, full, shift]})
    assert triple.confidence == Fraction(2, 3)
    assert triple.scores == evidence.scores
    assert alignment(full, taxa)[0] == alignment(shift, taxa)[0]
    assert alignment(full, taxa)[1] != alignment(shift, taxa)[1]

    only_core = refine(taxa, {"AB": trees["AB"]}, core, {}, thresholds)
    assert only_core["guide"] == only_core["initial_guide"] == "AB"
    assert only_core["admitted"] == only_core["final_margins"] == {}
    assert only_core["unadmitted"] == only_core["changes"] == []


def main():
    print(f"Validated {check_column_scores()} Fitch scores against ancestral assignments")
    print(f"Validated {check_margins()} margins against explicit joint scenarios")
    check_feedback()
    print("Validated the staged CLI replay, unsafe-move veto and repeated-alternative weights")


if __name__ == "__main__":
    main()
