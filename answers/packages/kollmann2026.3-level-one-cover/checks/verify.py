"""Exact construction and obstruction checks against independent reduction DP."""
from itertools import combinations

from level_one import (Gall, decompose, finite_cover, labels, obstruction,
                       reduce_together, to_network)
from network import apply, common_minimal, syntactic_cps


def checks_for(spec, brute=True):
    net = to_network(spec)
    net.check_tree_child()
    shape = decompose(net)
    assert labels(shape) == set(net.leaves)
    reflected = to_network(shape)
    assert reflected.reticulations
    assert len(reflected.reticulations) == len(net.reticulations)
    assert finite_cover(net) == (obstruction(spec) is None)
    witness = obstruction(shape)
    if witness is not None:
        T = to_network(witness)
        assert T.tree_key() in {tree.tree_key() for tree in net.restrictions(T.leaves)}
        assert len(T.leaves) == 3
        if brute:
            assert common_minimal(net,T) is None
        return 1
    count = 0
    for k in range(1,len(net.leaves)+1):
        for A in combinations(sorted(net.leaves),k):
            for target in net.restrictions(frozenset(A)):
                seq,surviving = reduce_together(shape,target)
                assert syntactic_cps(seq)
                prefix = net
                for pick in seq:
                    actual = prefix.pick(pick)
                    assert actual != prefix
                    prefix = actual
                assert len(seq) == len(net.leaves) + len(net.reticulations)-1
                assert prefix.leaves == apply(target,seq).leaves == {surviving}
                if brute:
                    assert common_minimal(net,target) is not None
                count += 1
    return count


def main():
    positive = []
    bad = []
    for p in range(5):
        for q in range(5):
            if p+q == 0:
                continue
            left = tuple(f"a{i}" for i in range(p))
            right = tuple(f"b{i}" for i in range(q))
            model = Gall(left,right,"h")
            if min(p,q)==0 and max(p,q)>=3:
                assert not finite_cover(to_network(model))
                bad.append(model)
            else:
                assert finite_cover(to_network(model))
                positive.append(model)
    short = Gall((),("a","b"),"h")
    normal = Gall(("x",),("y",),"z")
    long = Gall((),("g","i","j"),"k")
    positive += [
        (short,normal),
        Gall((short,),(),("u","v")),
        Gall((),("outside",normal),short),
        Gall((short,("s","t")),("q","p"),normal),
        (Gall(("l",),(),"m"), (short,normal)),
    ]
    bad += [
        (long,short),
        Gall((),("w",long),"q"),
        Gall((("w","x"),),("a","b"),long),
        Gall((),(short,normal,"s"),"d"),
    ]
    count = sum(checks_for(x,brute=len(labels(x)) <= 6) for x in positive)
    bad_count = sum(checks_for(x) for x in bad)
    print(f"Checked {count} common-survivor constructions across {len(positive)} finite level-one networks.")
    print(f"Verified {bad_count} explicit uncovered triples, including nested attachments.")


if __name__ == "__main__":
    main()
