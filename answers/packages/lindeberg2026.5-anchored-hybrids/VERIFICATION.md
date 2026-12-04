# Verification

The checker determines every required LCA from the network's reachability order, tests actual strict comparisons, and recomputes the hybrid totals and undirected blocks. It also checks the lower bounds on independent small DAGs, including the existence of a highest hybrid for each nonprincipal membership set.

The recorded audit covers 162 constructed networks, 102 antichain block optima, 6,791 strict LCA comparisons, 32,968 arbitrary DAG global bounds, 465 arbitrary rooted block bounds, and 15,804 highest-hybrid witnesses. The constructed trials include examples with repeated memberships, nested clusters, multiple independent overlap components, and leaves outside every prescribed cluster.

The TeX was rendered into the accompanying PDF. The draft Lean statements define the anchored realization, global count, and undirected block objective. Six matching targets remain unfinished. Lean and Comparator were deferred.
