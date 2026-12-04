# Verification

Run `python checks/verify.py` from the package root. The exact verifier independently enumerates every nonempty edge subset and tests its connectivity and native LvD boundary count. It examines each bipartition of the subset to enumerate all legal joins, obtains the frontier from those literal joins, and validates the reconstructed schedules.

The comparison covers 47 rooted binary shapes with two through eight tips, 4,014 components, 13,072 legal joins and 76 optimal schedules. The caterpillar formula is separately checked for eight, 16 and 32 tips. [Recorded results](checks/results.json)

The manuscript PDF was generated from its checked-in TeX. The standalone archive contains the Python reference implementation, exact verifier, fixture, manuscript, Lean draft and immutable dependency pins. The eleven formal targets cover finite signature and boundary identities, the exact abstract recurrence, the cherry projection count, and the caterpillar capacity and count. The component enumeration and projection argument are proved in the paper. All eleven proofs remain `sorry`. Lean and Comparator were deferred as requested.
