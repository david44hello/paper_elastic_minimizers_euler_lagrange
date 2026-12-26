<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below, zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof library builds and its mapped declarations use only the standard axioms. | Passed |
| nanoda | An independent checker verified the proofs of the three compared statements. | Passed |
| Comparator | The proofs match the three stated Lean declarations and their definitions. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_elastic_minimizers_euler_lagrange/
<!-- LIVE-LINKS-END -->

# A Knotted Dent Can Stop Elastic Energy Minimizers from Satisfying the Euler–Lagrange Equation

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange).

### What the statements say

An admissible deformation is a map of finite energy with integrable values and integrable first weak derivatives, taken in its continuous representative on the closure, that agrees with the prescribed displacement at every boundary point.

The three main results are Theorems 1.1 and 1.2 and Proposition 3.1. The three statements selected for comparison are Theorems 1.1 and 1.2 and their applications to both explicit densities. Proposition 3.1 is proved and audited separately in this library. All four statements are conditional on named results from the literature. The cited results are passed as theorem parameters. They are not proved in this package. There are no additional axiom declarations or computer calculations taken on trust. The standard Lean axioms are propositional extensionality, classical choice and quotient soundness.

* **Theorem 1.1** (`Elastic.theorem_1_1`). For every density satisfying (W1)–(W3) with p > 3, 2 < q ≤ p and 1/(q−2) ≤ s < p/(p−2), there exist a smooth three-dimensional body and smooth displacement data for which the minimum is attained. Every admissible deformation with energy at most the minimum plus one has stress outside local L¹, admits a compactly supported smooth test with nonintegrable stress pairing, has essential infimum of the Jacobian determinant zero, and fails to be injective on the closure. The body is diffeomorphic to a ball and is not a round ball. The boundary data extend to an orientation-preserving diffeomorphism of the closed body onto its image.
* **Theorem 1.2** (`Elastic.theorem_1_2`). For every density satisfying (W1) and (W2) with p > 3, 1 < q ≤ p and 1 ≤ s < p/(p−2), there exist such a body and such data for which the minimum is attained and is strictly below the finite infimum over admissible Lipschitz deformations. When the assumptions overlap, one body and one displacement serve both theorems.
* **Examples for Theorems 1.1 and 1.2** (`Elastic.model_cases`). The same four published inputs apply to the full model statement. On positive determinants the models sum the p-th power of the Frobenius norm and the inverse s-th power of the determinant, with or without the p-th power of the Frobenius norm of the cofactor. The cofactor exponent q in (W2) is p with that term and p/2 without it. Both densities are infinite at nonpositive determinants. For p > 3 and s > 0, both satisfy the constitutive hypotheses and are invariant under rotations on either side. With the cofactor term, Theorem 1.1 applies for 1/(p−2) ≤ s < p/(p−2). Without the term, it applies for p > 3+√5 and 2/(p−4) ≤ s < p/(p−2). Both give Theorem 1.2 for p > 3 and 1 ≤ s < p/(p−2).
* **Proposition 3.1** (`Elastic.proposition_3_1`). For p > 2 and 0 < s < 1/2 the minimum for the planar density without a cofactor term is attained on the square (−1,1)² with trace (x₁, x₁²x₂). The stress fails to be locally integrable for every admissible deformation. Let y be an admissible deformation and let φ be a smooth vertical vector field compactly supported in the square. If the second component of φ is nonzero at a point in the square where the first component of y vanishes, then y + τφ has infinite energy for every nonzero real τ.

### Published inputs

The three compared statements each have four hypotheses.

1. `Published.ballSpace` specializes Ball’s [Some Open Problems in Elasticity](https://doi.org/10.1007/0-387-21791-6_1), Theorem 2.1 (2002), to a smooth ball-like body with full displacement data, a nonempty admissible class and a density satisfying (W1). It requires both the quadratic and three-halves cofactor lower bound and coercivity of order p > 3. The input gives the minimizer in its continuous representative with pointwise boundary values. The proof supplies the comparison field and growth estimates.
2. `Published.degreeSpace` applies to continuous locally Sobolev maps of exponent p > 3 with positive determinant almost everywhere and equal to the identity outside a compact set. Integrating the determinant on the preimage of any Borel set gives its volume. The local formula gives an integer degree on target balls disjoint from the image of the boundary of a bounded open set. See Fonseca and Gangbo, [Local Invertibility of Sobolev Functions](https://doi.org/10.1137/S0036141093257416), Section 2, Lemma 2.4(iii), formula (13) (1995). The [guide](WHAT_TO_READ.md) explains the passage to these measure identities.
3. `Published.coareaSpace` gives weighted coarea for a continuous map from an open subset of ℝ³ to ℝ² with nonnegative second coordinate, locally Lᵖ values and weak derivative in Lᵖ on the open set, p > 2. See Malý, Swanson and Ziemer, [The coarea formula for Sobolev mappings](https://arxiv.org/abs/math/0112008), Theorem 1.1, formula (1.2) (2003).
4. `Published.palais` specializes Corollary 2 of Palais, [Extending diffeomorphisms](https://doi.org/10.1090/S0002-9939-1960-0117741-0) (1960), to pairs of smoothly embedded closed balls of positive radius on the three-sphere. Lean constructs the embeddings at each use.

Proposition 3.1 uses two hypotheses. `Published.ballPlane` specializes Ball’s [existence theorem](https://doi.org/10.1007/BF00279992), Theorem 7.6 (1977), to the planar density on the square with full displacement, zero loads and a finite-energy competitor. `Published.coareaPlane` uses the scalar case of the same coarea theorem on the continuous first coordinate. Lean proves the planar Jacobian identity for continuous representatives on the closed square with common trace, Lᵖ weak gradients for p > 2 and positive determinant almost everywhere. The library also proves the Hölder estimate of Morrey for the spatial fields in Section 2.

Two supporting statements use additional published inputs. Lemma 2.1(i) uses `Published.areaSpace`, the area formula with multiplicity of Marcus and Mizel, [Theorem 2](https://doi.org/10.1090/S0002-9904-1973-13319-1) (1973). The supplementary stationarity identities for the models use `Published.ballStationary`, Ball’s Theorem 2.3 (2002) for the two stress products. Neither is used by the compared proofs.

### Scope and proof route

The formal statements use continuous representatives of supercritical Sobolev maps with distributional gradients. Equality of traces is expressed as equality on the boundary. The general embedding and trace theorems behind this convention and the historical discussion are outside the formalization. The library includes the auxiliary results and identifies their hypotheses in the claim map. It derives both supplementary equilibrium identities for minimizers of the two model densities given `Published.ballStationary`. Under the hypotheses of Theorem 1.1 it proves Remark 7.1 on removing the gap given `Published.degreeSpace`, `Published.coareaSpace` and `Published.palais`. These are outside the three-statement comparison. The [guide](WHAT_TO_READ.md) and [claim map](CLAIM_MAP.tsv) describe the correspondence to the paper.

The proof constructs the reference map using elliptic functions and a hexagonal lattice. A two-sheeted cover and winding prove the longitude obstruction. A rounded cylinder in the three-sphere realizes the required cuts directly. These give a different implementation of the geometry in Sections 4 and 5. The eight modules under `TauCeti/` are from [AxiomMath/RamanujanPetersson](https://github.com/AxiomMath/RamanujanPetersson/tree/a539234407dd4fe77ed22fa54c9d6981c00fe5ec/TauCeti), adapted there from Tau Ceti’s [analysis](https://github.com/TauCetiProject/TauCeti/tree/12f052f135ad64b77f5eb238c44a85138a7b175d) and [algebraic geometry](https://github.com/TauCetiProject/TauCeti/tree/f0db0fdb27211d37c49fc67c79c7c23115698d2f) modules. They include the proofs of the uniformization and addition theorems.

### How to verify

Install Lean through [elan](https://github.com/leanprover/elan). From the `lean` folder run

```sh
bash scripts/check.sh
```

The project pins Lean and Mathlib v4.37.1. The check builds the library and the solution and compares Lean's axiom reports for all declarations in the claim map with the included audit. A successful check ends with `PASS Build, source scan and mapped declaration audit.` The independent comparison uses `lake comparator --config=comparator.json`. Only the three declarations in `RegistryChallenge.lean` have intentionally open proof bodies. The solution has no dependency on that file.

Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0. The files under `TauCeti/` retain their own notices and licenses.
