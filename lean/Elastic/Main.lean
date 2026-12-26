-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Construction
public import Elastic.Morrey

@[expose] public section

namespace Elastic

/-- Theorems 1.1 and 1.2, with a common choice of body and boundary
diffeomorphism in the overlap of the two parameter ranges. -/
theorem three_dimensional (ball : Published.ballSpace) (degree : Published.degreeSpace)
    (coarea : Published.coareaSpace)
    (palais : Published.palais) : mainTarget ∧ lavrentievTarget :=
  three_dimensional_reduction ball degree Cone.morrey.modulus coarea (build_family palais)

/-- Theorem 1.1, given Ball existence, degree, vector coarea and Palais.
Assume W1–W3, p > 3, 2 < q ≤ p and 1/(q−2) ≤ s < p/(p−2). The conclusion
covers every admissible deformation of energy at most the attained minimum plus one. -/
theorem theorem_1_1 (ball : Published.ballSpace) (degree : Published.degreeSpace)
    (coarea : Published.coareaSpace)
    (palais : Published.palais) : mainTarget :=
  (three_dimensional ball degree coarea palais).1

/-- Theorem 1.2, given Ball existence, degree, vector coarea and Palais.
Assume W1 and W2, p > 3, 1 < q ≤ p and 1 ≤ s < p/(p−2). The same witnesses
give the near-minimum conclusions whenever the hypotheses of Theorem 1.1
hold for this W and s, allowing fresh exponents p and q. -/
theorem theorem_1_2 (ball : Published.ballSpace) (degree : Published.degreeSpace)
    (coarea : Published.coareaSpace)
    (palais : Published.palais) : lavrentievTarget :=
  (three_dimensional ball degree coarea palais).2

end Elastic
