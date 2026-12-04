"""Regenerate standalone challenge and solution targets from the Lean draft."""
from pathlib import Path

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "StrongDuplications"
challenge_namespace = theory + "Challenge"
defs = (lean / theory / "Defs.lean").read_text()
main = (lean / theory / "Main.lean").read_text()
definitions = defs.split(f"namespace {theory}\n", 1)[1].rsplit(f"end {theory}", 1)[0]
theorems = main.split(f"namespace {theory}\n", 1)[1].rsplit(f"end {theory}", 1)[0]
directory = lean / "palomar" / theory
options = "set_option autoImplicit false\n\n@[expose] public section\n\n"
claims = f"namespace {challenge_namespace}\n\nopen {theory}\n{theorems}end {challenge_namespace}\n"
challenge = (
    "module\n\npublic import Mathlib\n\n"
    "/-! Species vertices are binary addresses in a finite rooted tree.\n"
    "Gene markers can lie at species leaves or at internal vertices.\n"
    "The original method counts strong duplications only at internal species vertices. -/\n\n"
    f"{options}namespace {theory}\n{definitions}end {theory}\n\n{claims}"
)
solution = f"module\n\npublic import {theory}.Defs\n\n{options}{claims}"
for filename, content in (("Challenge.lean", challenge), ("Solution.lean", solution)):
    (directory / filename).write_text(content)
