# A Knotted Dent Can Stop Elastic Energy Minimizers from Satisfying the Euler-Lagrange Equation

This repository contains Lean 4 proofs for [the paper by Dave Goel](https://doi.org/10.5281/zenodo.25646631).

An admissible deformation is a map of finite energy with integrable values and integrable first weak derivatives, taken in its continuous representative on the closure, that agrees with the prescribed displacement at every boundary point.

The three-dimensional results give smooth bodies and smooth boundary data for which minimizers exist. Under the hypotheses of Theorem 1.1, every admissible deformation within one energy unit of the minimum has nonintegrable stress on a compact part of the body. Under the hypotheses of Theorem 1.2, the infimum over admissible Lipschitz deformations is finite and strictly exceeds the minimum. The comparison covers these two theorems and their applications to both model energies, given four published inputs. The library also proves the separate planar example of Proposition 3.1 given two published inputs.

The [Lean folder](lean/README.md) contains the proof library, the hypotheses and instructions for verification.

Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0. The included Tau Ceti files retain their own notices.
