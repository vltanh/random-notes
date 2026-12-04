"""Validate circular reconstruction against independent switching distances."""
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from blob import (Blob, Fingerprint, candidates, circular_order, displayed_quartets,
                  nontrivial, present_splits, recover)


def order_signature(order):
    i = order.index(min(order))
    one = order[i:] + order[:i]
    return min(one, (one[0],*reversed(one[1:])))


def main():
    candidate_roundtrips = 0
    complete_fingerprint_comparisons = 0
    cross_level_classes = 0
    ambiguous_classes = 0
    shared_centers = 0
    for n in range(4,9):
        order = tuple(range(n))
        exact_tables = {}
        for blob in candidates(order):
            table = dict(displayed_quartets(blob))
            exact_tables[blob] = table
            assert order_signature(circular_order(order,table)) == order_signature(order)
            actual = present_splits(order,table)
            stars, cross = blob.fingerprint()
            derived = {(i,j) for i,j in combinations(range(n),2) if nontrivial(i,j,n)
                       and any(s.contains((i,j)) for s in stars)}
            derived.update(cross)
            assert derived == actual
            assert Fingerprint(n,actual).matches(blob)
            found = recover(order,table,len(blob.hybrids))
            assert dict(displayed_quartets(found)) == table
            if len({s.center for s in stars}) < len(stars):
                shared_centers += 1
            candidate_roundtrips += 1

        groups = {}
        for b,t in exact_tables.items():
            groups.setdefault(tuple(t.items()),[]).append(b)
        for t,group in groups.items():
            actual = dict(t)
            target = Fingerprint(n,present_splits(order,actual))
            for check in exact_tables:
                assert target.matches(check) == (exact_tables[check] == actual)
                complete_fingerprint_comparisons += 1
            if len(group)>1:
                ambiguous_classes += 1
            if {len(blob.hybrids) for blob in group} == {1,2}:
                cross_level_classes += 1

    rng = Random(139)
    randomized = 0
    for n in range(9,15):
        for _ in range(8):
            order = list(range(n))
            rng.shuffle(order)
            u,v = sorted(rng.sample(range(n),2))
            h,k = rng.randrange(u,v),rng.choice(list(range(v,n))+list(range(u)))
            original = Blob(tuple(order),(h,k),(u,v))
            table = dict(displayed_quartets(original))
            assert dict(displayed_quartets(recover(order,table,2))) == table
            randomized += 1

    b = Blob((0,1,2,3),(0,))
    four = dict(displayed_quartets(b))
    try:
        recover(b.order,{})
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a missing quartet")
    try:
        recover(b.order,{next(iter(four)):7})
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a three-resolution quartet")
    print(json.dumps({
        "exhaustively_regenerated_bloblets": candidate_roundtrips,
        "all_classes_vs_candidates_fingerprints": complete_fingerprint_comparisons,
        "distinct_ambiguous_classes": ambiguous_classes,
        "ambiguous_classes_containing_both_levels": cross_level_classes,
        "shared_star_center_cases": shared_centers,
        "randomized_order_and_blob_checks": randomized,
        "invalid_tables_rejected": 2,
    },indent=2))


if __name__ == "__main__":
    main()
