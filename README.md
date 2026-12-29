# Ball's (2002) Elasticity Problems 5 and 6: 3D Minimizers Need Not Satisfy the Euler–Lagrange Equation

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/TCJXW.DVLGB  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25735807  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25646631  
**Hexagon Math:** https://hexagonmath.org/2612.08329

## Abstract

In three-dimensional nonlinear elasticity, the stored energy W(A) blows up as det A → 0⁺ for 3×3 deformation gradients A, which can block the standard additive-variation argument. Problems 5 and 6 of Ball's list of open problems in elasticity (2002) ask whether energy minimizers satisfy the weak Euler–Lagrange equation and have Jacobian bounded away from zero. We answer both questions in the negative for the pure displacement problem on smooth domains that are diffeomorphic to a ball, though not round balls, with smooth boundary data extending to an orientation-preserving diffeomorphism. The examples cover a class of polyconvex stored energies with polynomial and inverse-determinant growth and stress-coercivity bounds, including the isotropic, frame-indifferent energies W(A) = |A|^p + |cof A|^p + (det A)^(−s) for p > 3 and 1/(p − 2) ≤ s < p/(p − 2), with W = ∞ for det A ≤ 0. Minimizers exist, but the Piola–Kirchhoff stress of every minimizer is not locally integrable, so for each minimizer there is a smooth compactly supported test field whose Euler–Lagrange integral does not exist as a finite Lebesgue integral. Every minimizer also has Jacobian essential infimum zero and has energy strictly below that of every admissible homeomorphism. For 1 ≤ s < p/(p − 2), the same bodies give a strict Lavrentiev gap between continuous finite-energy and Lipschitz admissible deformations. The body is a ball with a knotted dent that almost closes up, and the boundary data untie the knot.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange/tree/main/lean (see the [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md)). Lean 4 and `nanoda` 0.4.32 checked the proofs. The three statements checked by `lake comparator` are Theorems 1.1 and 1.2 and their applications to both model densities. Each uses Ball’s spatial existence theorem, the degree formula, vector coarea and Palais’s extension theorem. Under the assumptions of Theorem 1.1, every admissible deformation with energy at most the minimum plus one has stress outside local L¹ and a smooth compactly supported test with a nonintegrable stress pairing. Under the assumptions of Theorem 1.2, the attained minimum is strictly below the finite Lipschitz infimum. The same body and displacement work when the hypotheses overlap. The library separately proves the planar example of Proposition 3.1 given Ball’s planar existence theorem and scalar coarea. The multiplicity result uses the area formula of Marcus and Mizel. The additional equilibrium identities for the two models use Ball’s stationarity theorem. These published results are passed as theorem parameters. They are not proved in this package. The [Lean README](lean/README.md) lists these inputs and explains the continuous representative and boundary trace conventions. The proof library declares no custom axioms.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_elastic_minimizers_euler_lagrange/

## Contents

- `paper/elastic_minimizers_euler_lagrange_v3.pdf`: the paper (v3, 18 pages).
- `paper/elastic_minimizers_euler_lagrange_v3.tex`: its LaTeX source.
- `paper/fig1_exponent_regime.pdf, paper/fig2_knotted_dent_mechanism.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange/blob/main/timestamps/v1.01/SHA256SUMS.txt) (174 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 08:55:21 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 08:55 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 04:27:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981641** (`2026-12-26 04:40:55 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 10:06:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981674** (`2026-12-26 10:15:39 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_elastic_minimizers_euler_lagrange/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 02:35:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982091** (`2026-12-29 02:40:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
