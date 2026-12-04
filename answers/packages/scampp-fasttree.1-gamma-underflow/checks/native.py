"""Replay pplacer v1.1.alpha19 and optionally gPlace 0.1.2 on matched fixtures."""

import argparse
from hashlib import md5
import json
from math import isfinite
from pathlib import Path
import re
from subprocess import run

from reference import RATES, SITES, SIZES, attach, base, likelihood, make_tree, newick, parse_fixture_jplace


ALPHAS = {"gamma-0.05": 0.05, "gamma-0.1": 0.1, "gamma-1": 1.0}
OUTCOMES = {
    "cat": (True,) * 6,
    "gamma-0.05": (True, False, False, False, False, False),
    "gamma-0.1": (True,) * 6,
    "gamma-1": (True,) * 6,
}


def write_json(path, value):
    path.write_text(json.dumps(value) + "\n")


def fasta(tip):
    return f">{tip}\n" + "".join("ACGT"[base(tip, j)] for j in range(SITES)) + "\n"


def fixture(root, count):
    root.mkdir(parents=True, exist_ok=True)
    (root / "query.fa").write_text(fasta("query"))
    refs = "".join(fasta(f"T{i}") for i in range(count))
    tree = newick(make_tree(count)) + "\n"
    for name in RATES:
        pkg = root / f"{name}.refpkg"
        pkg.mkdir(exist_ok=True)
        files = {"aln_fasta": "refs.fa", "tree": "tree.nwk", "phylo_model": "model.json"}
        (pkg / "refs.fa").write_text(refs)
        (pkg / "tree.nwk").write_text(tree)
        model = {
            "empirical_frequencies": True, "datatype": "DNA", "subs_model": "GTR",
            "subs_rates": dict.fromkeys(("ac", "ag", "at", "cg", "ct", "gt"), 1.0),
        }
        if name == "cat":
            model |= {
                "ras_model": "Price-CAT",
                "Price-CAT": {"n_cats": 1, "Rates": [1.0], "SiteCategories": [1] * SITES},
            }
        else:
            model |= {"ras_model": "gamma", "gamma": {"alpha": ALPHAS[name], "n_cats": 4}}
        write_json(pkg / "model.json", model)
        sums = {key: md5((pkg / file).read_bytes()).hexdigest() for key, file in files.items()}
        write_json(pkg / "CONTENTS.json", {
            "metadata": {"locus": "rotated JC69", "format_version": "1.1"},
            "files": files, "md5": sums, "log": [], "rollback": None, "rollforward": None,
        })


def placement(command, directory, model, slug, flags=()):
    dest = directory / f"{slug}.jplace"
    if dest.exists():
        dest.unlink()
    argv = [*command, "-j", "1", "-c", str(directory / f"{model}.refpkg"),
            "-o", str(dest), "--max-pitches", "3", "--no-pre-mask",
            *flags, str(directory / "query.fa")]
    output = run(argv, capture_output=True, text=True, check=False)
    (directory / f"{slug}.log").write_text(output.stdout + "\n" + output.stderr)
    output.check_returncode()
    # Failed runs emit the bare, non-JSON spellings -inf and -nan.
    raw = re.sub(r"(?<=[,\[])\s*-(inf|nan)(?=\s*[,\]])",
                 lambda m: "-Infinity" if m[1] == "inf" else "NaN", dest.read_text())
    obj = json.loads(raw)
    rows = [dict(zip(obj["fields"], row)) for row in obj["placements"][0]["p"]]
    assert rows
    return obj["tree"], rows


def compare_coordinates(tree, rows, model):
    root = parse_fixture_jplace(tree)
    deviations = []
    for row in rows:
        placed = attach(root, row["edge_num"], row["distal_length"], row["pendant_length"])
        expected = likelihood(placed, RATES[model])
        deviations.append(abs(row["likelihood"] - expected))
    return max(deviations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pplacer", type=Path, required=True)
    parser.add_argument("--gplace-python", type=Path, help="Python with gtdb-gplace 0.1.2 installed")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    stock = [str(args.pplacer.resolve())]
    version = run([*stock, "--version"], check=True, capture_output=True, text=True).stdout
    assert "v1.1.alpha19-0-g807f6f3" in version, version
    print("tips\tmodel\tstock best log likelihood")
    for index, count in enumerate(SIZES):
        directory = args.output.resolve() / f"case-{count}"
        fixture(directory, count)
        for model, expected_finite in OUTCOMES.items():
            tree, rows = placement(stock, directory, model, f"pplacer-{model}")
            if expected_finite[index]:
                assert all(isfinite(r["likelihood"]) and isfinite(r["like_weight_ratio"]) for r in rows)
            else:
                assert all(r["likelihood"] == float("-inf") for r in rows)
                assert all(not isfinite(r["like_weight_ratio"]) for r in rows)
            print(f"{count}\t{model}\t{max(r['likelihood'] for r in rows):.12g}")
            if count == 1024 and model == "cat":
                error = compare_coordinates(tree, rows, model)
                print("stock CAT largest fixed-coordinate gap:", error)
                assert error < 1e-5

    if args.gplace_python:
        py = str(args.gplace_python.absolute())
        version = run([py, "-c", "from importlib.metadata import version; print(version('gtdb-gplace'))"],
                      check=True, capture_output=True, text=True).stdout.strip()
        assert version == "0.1.2", version
        command = [py, "-m", "gplace", "place"]
        directory = args.output.resolve() / "case-1024"
        _, broken = placement(command, directory, "gamma-0.05", "gplace-legacy")
        assert all(r["likelihood"] == float("-inf") for r in broken)
        tree, fixed = placement(command, directory, "gamma-0.05", "gplace-fixed",
                                ("--fix_gamma_underflow",))
        assert all(isfinite(r["likelihood"]) and isfinite(r["like_weight_ratio"]) for r in fixed)
        error = compare_coordinates(tree, fixed, "gamma-0.05")
        print("gPlace repaired best score:", max(r["likelihood"] for r in fixed))
        print("gPlace repaired largest fixed-coordinate gap:", error)
        assert error < 1e-5


if __name__ == "__main__":
    main()
