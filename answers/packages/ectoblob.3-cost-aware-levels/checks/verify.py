"""Exact replay comparisons, finite multinomial risk and release selector fixture."""

from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
from random import Random
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from levels import (Batch, Scenario, Step, choose, optimal_schedule, risks_on_grid,
                    source_trace_from_release)


def independent_risk(batch, alpha, beta, rule):
    risk = Q(0)
    for scenario in batch.scenarios:
        kept = frozenset(edge for edge,p in scenario.star if not p > beta)
        trace = scenario.trace(kept)
        if rule == "early":
            step = next(node for node in trace if not node.p < alpha)
        else:
            step = trace[0]
            for i in range(len(trace)-1, -1, -1):
                if trace[i].p < alpha:
                    step = trace[i+1]
                    break
        false = len(step.retained.difference(scenario.truth))
        missed = len(scenario.truth.difference(step.retained))
        risk += scenario.mass * (scenario.false_edge_cost*false+scenario.missed_edge_cost*missed)
    return batch.weight*risk


def random_scenario(seed):
    random = Random(seed)
    edges = frozenset((0,1,2))
    stars = tuple((edge,Q(random.randint(0,4),4)) for edge in sorted(edges))
    truth = frozenset(edge for edge in edges if random.randrange(2) == 0)
    states = [frozenset(edge for edge, bit in zip(sorted(edges), bits) if bit)
              for bits in product(range(2),repeat=len(edges))]
    p = {state: Q(random.randint(0,4),4) if state else Q(1) for state in states}
    edge_scores = {state: {edge: random.randrange(3) for edge in state}
                   for state in states if state}

    def trace(retained):
        steps = [Step(retained,p[retained])]
        while retained:
            scores = edge_scores[retained]
            cutoff = min(scores.values())
            retained = frozenset(edge for edge in retained if scores[edge] > cutoff)
            steps.append(Step(retained,p[retained]))
        return tuple(steps)

    return Scenario(stars,truth,trace,Q(1,2), Q(1+random.randrange(3)), Q(1+random.randrange(3)))


def brute_optimum(batches, rule):
    # Endpoints plus one interior point in every numerical cell. The set
    # comes from *all* survivor subsets, independently of the optimizer's grid.
    points = {Q(j,4) for j in range(5)}
    for batch in batches:
        points.update((*batch.alpha_band,*batch.beta_band))
    points = sorted(points)
    samples = sorted(set(points) | {(a+b)/2 for a,b in zip(points,points[1:])})
    choices = [
        [(a,b,independent_risk(batch,a,b,rule))
         for a in samples for b in samples
         if batch.alpha_band[0] <= a <= batch.alpha_band[1]
         and batch.beta_band[0] <= b <= batch.beta_band[1]]
        for batch in batches
    ]
    return min(sum(item[2] for item in schedule) for schedule in product(*choices)
               if all(b[0] <= a[0] and b[1] <= a[1] for a,b in zip(schedule,schedule[1:])))


def check_grid():
    surfaces = 0
    samples = 0
    for rep in range(24):
        early_band = (Q(1,8),Q(7,8))
        later_band = (Q(1,4),Q(3,4))
        batches = [
            Batch((random_scenario(2*rep),random_scenario(2*rep+1)),early_band,early_band),
            Batch((random_scenario(3*rep+80),random_scenario(3*rep+81)),later_band,later_band,Q(3)),
        ]
        for rule in ("early","late"):
            alphas, betas, grids = risks_on_grid(batches,rule)
            for batch, grid in zip(batches, grids):
                for i,beta in enumerate(betas):
                    for j,alpha in enumerate(alphas):
                        if (batch.alpha_band[0] <= alpha <= batch.alpha_band[1]
                                and batch.beta_band[0] <= beta <= batch.beta_band[1]):
                            actual = independent_risk(batch,alpha,beta,rule)
                            assert grid[i][j] == actual
                            samples += 1
                        else:
                            assert grid[i][j] is None
            fit = optimal_schedule(batches,rule)
            assert fit.risk == brute_optimum(batches,rule)
            assert fit.risk == sum(independent_risk(b,a,v,rule) for b,(a,v) in zip(batches,fit.levels))
            assert all(b[0] <= a[0] and b[1] <= a[1] for a,b in zip(fit.levels,fit.levels[1:]))
            surfaces += 1
    return surfaces, samples


def triple_counts(n):
    for a in range(n+1):
        for b in range(n-a+1):
            yield a,b,n-a-b


def law_mass(counts, probs):
    a,b,c=counts
    n=a+b+c
    return comb(n,a)*comb(n-a,b)*probs[0]**a*probs[1]**b*probs[2]**c


def exact_tests(n):
    counts = list(triple_counts(n))
    star = {}
    for observed in counts:
        threshold = sum(x*x for x in observed)
        star[observed] = sum(law_mass(sample,(Q(1,3),)*3) for sample in counts
                             if sum(x*x for x in sample) >= threshold)
    t1 = {}
    for observed in counts:
        a,b,c = observed
        # Exact tests of the two defining conditions of the same T1 null.
        p_equal = sum(Q(comb(b+c,i),2**(b+c)) for i in range(b+c+1)
                      if abs(2*i-(b+c)) >= abs(b-c))
        p_rank = sum(Q(comb(n,i)*2**(n-i),3**n) for i in range(a+1))
        t1[observed] = min(Q(1),2*min(p_equal,p_rank))
    return counts,star,t1


def quartet_risk(n, fp, fn):
    counts,star,t1 = exact_tests(n)
    scenarios = []
    one = frozenset({"e"})
    empty = frozenset()
    for probs, truth in (((Q(1,3),)*3,empty), ((Q(1,2),Q(1,4),Q(1,4)),one)):
        for a in counts:
            def trace(retained, probability=t1[a]):
                terminal = Step(empty,Q(1))
                return (Step(one,probability),terminal) if retained else (terminal,)
            scenarios.append(Scenario((("e",star[a]),),truth,trace,law_mass(a,probs)/2,Q(fp),Q(fn)))
    bounds = (Q(1,100),Q(99,100))
    return Batch(tuple(scenarios),bounds,bounds)


def check_cases():
    empty = frozenset()
    e = frozenset({"e"})
    early_path = (Step(e,Q(1)),Step(empty,Q(1)))
    alpha = Q(1,20)
    assert choose(early_path,alpha,"early").retained == e
    assert choose(early_path,alpha,"late").retained == e
    assert choose(source_trace_from_release(early_path),alpha,"early").retained == empty
    assert choose(source_trace_from_release(early_path),alpha,"late").retained == empty

    trace = (Step(frozenset({1,2}),Q(1,2)),Step(frozenset({1}),Q(1,4)),Step(empty,Q(1)))
    assert choose(trace,Q(1,2),"early") == trace[0]
    assert choose(trace,Q(1,2),"late") == trace[2]
    assert choose(trace,Q(1,4),"late") == trace[0]

    scenarios = tuple(quartet_risk(12,*costs) for costs in ((1,5),(5,1)))
    fits = [optimal_schedule((batch,)) for batch in scenarios]
    for batch, fit in zip(scenarios,fits):
        assert fit.risk == independent_risk(batch,*fit.levels[0],"early")
        assert fit.risk < independent_risk(batch,Q(1,20),Q(4,5),"early")
    assert fits[0].levels != fits[1].levels
    makes_trace = lambda retained: ((Step(retained,Q(0)),Step(empty,Q(1)))
                                    if retained else (Step(empty,Q(1)),))
    open_batch = Batch((Scenario((("e",Q(0)),),empty,makes_trace,Q(1)),))
    open_fit = optimal_schedule((open_batch,))
    assert open_fit.risk == 0 and all(0 < p < 1 for p in open_fit.levels[0])

    for costs, fit in zip(((1,5),(5,1)),fits):
        print(f"Costs {costs}, levels {fit.levels[0]}, loss {float(fit.risk):.8f}.")


def check_native_source(path):
    source = Path(path).read_bytes()
    declared = "db11468fa4c5d7da8c226a4968e936ca2c4dd90163e87232f47df6b23ec8a1b1"
    assert sha256(source).hexdigest() == declared
    text = source.decode()
    assert len(re.findall(r"pTreeList = c\(pTree\)",text)) == 3
    assert text.count("small = which(pTreeList < alpha)") == 3
    assert text.count("out$indexEarly = which(pTreeList > alpha)[1]") == 3
    assert text.count("out$indexLate = max(small) + 1") == 3
    print("PASS: pinned release stores the pre-star row and scans it in all three variants.")


if __name__ == "__main__":
    surfaces, samples = check_grid()
    check_cases()
    print(f"PASS: {surfaces} exact two-stage schedules and {samples} direct grid-risk checks.")
    if len(sys.argv) == 2:
        check_native_source(sys.argv[1])
