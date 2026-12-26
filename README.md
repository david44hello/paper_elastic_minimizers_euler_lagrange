# A Knotted Dent Can Stop Elastic Energy Minimizers from Satisfying the Euler-Lagrange Equation

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/TCJXW.DVLGB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25646632  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25646631

## Abstract

In nonlinear elasticity the stored energy W(A) tends to infinity as det A → 0⁺, and it has been open whether energy minimizers satisfy the weak form of the equilibrium equations. This is Problem 5 in Ball's list of open problems in elasticity (2002). We answer it in the negative for the pure displacement problem in three dimensions and for a range of stored energies with polynomial growth in A and A⁻¹. The body is diffeomorphic to a ball, but it is not a round ball, and the boundary data are smooth and extend to a diffeomorphism of the closed body onto its image. The examples include isotropic, frame-indifferent and polyconvex stored energies such as W(A) = |A|^p + |cof A|^p + (det A)^(−s) with any p > 3 and 1/(p − 2) ≤ s < p/(p − 2). Minimizers exist, but the Piola-Kirchhoff stress of every minimizer fails to be locally integrable, so for some test functions the integral in the weak equation does not exist as a finite Lebesgue integral. The Jacobian of a minimizer is not bounded away from zero, which answers Problem 6 of the same list in the negative, and no homeomorphism has energy close to the minimum. For 1 ≤ s < p/(p − 2) and bodies of the same kind, the infimum of the energy over Lipschitz deformations is strictly larger than the minimum, although all deformations of finite energy are continuous. The body is a ball with a knotted dent that almost closes up, and the boundary data untie the knot.

## Contents

- `paper/elastic_minimizers_euler_lagrange_v1.pdf`: the paper (v1, 13 pages).
- `paper/elastic_minimizers_euler_lagrange_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 04:27:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981641** (`2026-12-26 04:40:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
