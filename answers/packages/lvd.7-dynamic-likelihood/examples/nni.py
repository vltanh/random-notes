"""Score one accepted NNI on a five-tip, two-state example."""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from dynamic_likelihood import DynamicLikelihood

cache = DynamicLikelihood(states=2)
cache.add_vertex("root", (Fraction(1, 2), Fraction(1, 2)))
for vertex in ("central", "left", "right"):
    cache.add_vertex(vertex)
for vertex, state in zip("abcde", [0, 0, 1, 1, 0], strict=True):
    cache.add_vertex(vertex, (1 - state, state))

matrix = ((Fraction(9, 10), Fraction(1, 10)), (Fraction(1, 10), Fraction(9, 10)))
for parent, child in (("root", "central"), ("root", "e"), ("central", "left"),
                      ("central", "right"), ("left", "a"), ("left", "b"),
                      ("right", "c"), ("right", "d")):
    cache.link(parent, child, matrix)
print("before", cache.likelihood("root"))
cache.cut("a")
cache.cut("right")
cache.link("central", "a", matrix)
cache.link("left", "right", matrix)
print("after", cache.likelihood("root"))
cache.cut("a")
cache.cut("right")
cache.link("left", "a", matrix)
cache.link("central", "right", matrix)
assert cache.likelihood("root") == Fraction(657, 20000)
print("restored", cache.likelihood("root"))
