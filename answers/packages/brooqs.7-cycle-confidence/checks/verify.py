"""Exact e-value, confidence-set and sparse-certificate checks."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, exp, inf
from random import Random
from confidence import (
    Evidence, candidates, canonical, e_value, permitted, simultaneous, sparse_tests, split,
)


def model(order, hybrid, survival=None, inherit=Q(2,5)):
    """Enumerate parent-tree NMSC marginals in the input component order."""
    n = len(order)
    index = order.index(hybrid)
    order = order[index:] + order[:index]
    vertex = {x:i for i,x in enumerate(order)}
    if survival is None:
        survival = [Q(1, 2)] * (n-2)
    result = {}
    for q in combinations(sorted(order), 4):
        values = [Q(0)] * 3
        for direction, weight in ((order, inherit), (order[1:] + order[:1], 1-inherit)):
            a,b,c,d = (r for r in direction if r in q)
            s = Q(1)
            for k in range(vertex[b]-1, vertex[c]-1):
                s *= survival[k]
            major = split(q, a,b)
            for j in range(3):
                values[j] += weight*(1-2*s/3 if j == major else s/3)
        assert sum(values) == 1
        result[q] = values
    return result


def exact_signs(probs):
    return {(q,a,b) for q,m in probs.items() for a in range(3) for b in range(3) if m[a] > m[b]}


def naive(labels, evidence):
    for h in labels:
        for order in permutations(v for v in labels if v != h):
            if order[0] > order[-1]:
                continue
            closed = (h, *order)
            if all(permitted(tuple(sorted(w)), *w, h, evidence) for w in combinations(closed, 4)):
                yield canonical(closed), h


def exact_martingale():
    for a in range(20):
        for b in range(20):
            assert (e_value(a+1,b)+e_value(a,b+1))/2 == e_value(a,b)
            assert e_value(a+1,b) > e_value(a,b+1)
    for p in (Q(1,10), Q(1,3), Q(1,2)):
        for alpha in (Q(1,2), Q(1,5), Q(1,10), Q(1,40)):
            distribution = {0: Q(1)}
            mass = Q(0)
            for n in range(1, 25):
                updates = defaultdict(Q)
                for k, v in distribution.items():
                    updates[k+1] += p*v
                    updates[k] += (1-p)*v
                for a,v in updates.items():
                    if e_value(a,n-a) >= 1/alpha:
                        mass += v
                distribution = {a:v for a,v in updates.items() if e_value(a,n-a) < 1/alpha}
            assert mass + sum(distribution.values()) == 1
            assert mass <= alpha


def combinatorics():
    rng = Random(26384)
    for n in range(4, 12):
        for _ in range(20):
            order = list(range(n))
            rng.shuffle(order)
            h = rng.choice(order)
            equiv = canonical(tuple(order))
            probs = model(tuple(order), h, [Q(rng.randrange(1,9),10) for _ in range(n-2)])
            true = exact_signs(probs)
            sparse = sparse_tests(order,h)
            assert len(sparse) % 2 == 0 and len(sparse) <= 2 * (n-3 + (2 if n>4 else 0))
            assert sparse <= true
            expected = {(equiv,h)} if n > 4 else {(equiv,j) for j in order}
            assert set(candidates(order,true)) == expected
            assert set(candidates(order,sparse)) == expected
            if n <= 7:
                partial = {test for test in true if rng.random() < 0.5}
                assert set(candidates(order,partial)) == set(naive(order,partial))
                assert len(list(candidates(order,partial,limit=2))) <= 2

    # The sparse proof target remains valid in a strongly resolved tree.
    tree_probs = {(0,1,2,3): [Q(4,5),Q(1,10),Q(1,10)]}
    tree_signs = exact_signs(tree_probs)
    assert all(not sparse_tests(list(order),0) <= tree_signs
               for order in permutations(range(4)))

    first = [Q(2,5), Q(1,5), Q(2,5)]
    assert e_value(0,0) == 1
    assert sum(first) == 1


def replay_stream():
    """Use the same random number within each locus to correlate comparisons."""
    rng = Random(76394)
    order = (0,4,2,5,1,3)
    h = 0
    probabilities = model(order, h, [Q(1,3)]*4)
    selected = sparse_tests(order,h)
    held_out = Evidence(selected, Q(1,20))
    global_set = simultaneous(order, Q(1,20))
    assert len(list(candidates(order,global_set.crossed,limit=2))) == 2
    p_before = Q(1)
    for m in range(1, 601):
        u = rng.random()
        row = {q: 0 if u < p[0] else 1 if u < p[0]+p[1] else 2 for q,p in probabilities.items()}
        held_out.observe(row)
        global_set.observe(row)
        if m in (100,200,400,600):
            held_out.checkpoint(track_strength=True)
            p_now = held_out.conjunction_p()
            assert p_now <= p_before
            p_before = p_now
            global_set.checkpoint()
    assert selected == held_out.crossed
    assert held_out.conjunction_p() < Q(1,20)
    assert set(candidates(order,global_set.crossed)) == {(canonical(order),h)}


def kingman_replay():
    rng = Random(39248)
    order = tuple(range(6))
    ages = {0:5.0, 1:9.5, 2:9.5, 3:8.5, 4:7.5, 5:6.5, 6:10.0}
    ages.update({7+j: 0.0 for j in order})
    base = {1:6, 2:6, 3:2, 4:3, 5:4}
    base.update({7+j:j for j in order})

    def one_locus():
        parents = base | {0: (1 if rng.random() < 0.4 else 5)}
        lookup = {}
        children = {v: [] for v in ages}
        for v, parent in parents.items():
            children[parent].append(v)

        def visit(v):
            if not children[v]:
                return [{v-7}]
            current = [family for child in children[v] for family in visit(child)]
            t = ages[v]
            end = ages[parents[v]] if v in parents else inf
            while len(current) > 1:
                t += rng.expovariate(comb(len(current),2))
                if t >= end:
                    break
                i,j = sorted(rng.sample(range(len(current)),2), reverse=True)
                left,right = current.pop(i),current.pop(j)
                for a,b in product(left,right):
                    lookup[frozenset((a,b))] = t
                current.append(left | right)
            return current

        assert len(visit(6)) == 1
        row = {}
        for q in combinations(order,4):
            scores = []
            for b in q[1:]:
                complement = frozenset(q) - {q[0],b}
                scores.append(lookup[frozenset((q[0],b))] + lookup[complement])
            row[q] = scores.index(min(scores))
        return row

    sparse = sparse_tests(order,0)
    holdout = Evidence(sparse, Q(1,20))
    full = simultaneous(order,Q(1,20))
    for m in range(1, 1201):
        locus = one_locus()
        full.observe(locus)
        holdout.observe(locus)
        if m % 300 == 0:
            holdout.checkpoint()
            full.checkpoint()
    assert set(candidates(order,full.crossed)) == {(order,0)}
    assert holdout.crossed == sparse
    theory = model(order,0,[Q(exp(-1))]*4)
    assert all(abs(Q(full.counts[q][k],1200)-v) < Q(1,20)
               for q,p in theory.items() for k,v in enumerate(p))


if __name__ == "__main__":
    exact_martingale()
    combinatorics()
    replay_stream()
    kingman_replay()
    print("Verified 400 exact e-value recurrences and 12 exact stopped-null path laws.")
    print("Verified 160 exact population order fixtures, sparse certificates, a correlated 600-locus replay, and a 1,200-gene Kingman replay.")
