# False-positive SNP oracles

The [manuscript](docs/paper.pdf) answers part of [warnow2025.1](../../../questions/warnow2025.1.json). Two quartet trees allowed by the published positive-matrix model produce identical laws of the entire raw DNA alignment and oracle calls under an arbitrarily small per-pattern Type I cap. Both oracles accept every genuine SNP. The exact construction uses singular pendant matrices. Positive finite-branch Jukes–Cantor perturbations give a lower bound on the worst-case error at each finite sample size.

A frequency filter recovers all required splits when every true accepted split has mass at least \(a\) and the total accepted false mass is bounded by \(b<a\). Its error bound is \((|S|+1)\exp[-k(a-b)^2/2]\). A one-change probability bound and a bound on the chance of two or more changes give explicit model conditions ensuring a gap. The exact indistinguishability example occurs at \(a=b\). Estimation outside the gap can depend on further assumptions and information about the oracle and the raw data.

The [finite checker](checks/verify.py) enumerates every raw pattern and ancestral history for two exact examples and one finite-branch example. It verifies their conditional oracle budgets, exact joint-law equality or variation distance, the equality boundary and a finite threshold example.

## Lean and Palomar source

The [standalone Lean project](lean) and [Palomar files](lean/palomar/SnpOracleNoise) pin Lean and Mathlib. They state the interval criterion, exact example and sharp margin, finite-branch variation bound, testing implication, threshold bound and two-hit estimate. The manuscript treats the model-specific one-change bound and invokes the published network reconstruction theorem. All nine main proofs are unfinished. Lean compilation and Comparator replay are deferred.

## Credit

Tandy Warnow, Yasamin Tabatabaee and Steven N. Evans posed the source question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proofs, manuscript, finite checker and draft Lean package.
