# Kernel axiom audit

Lean reported dependencies for 74 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Elastic.Cone.avg_hasDerivAt` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Cone.morrey` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Cone.velocity_bound` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Equianharmonic.exterior_exists` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Equianharmonic.flatChart_exists` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Equianharmonic.toCurve_bijective` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Exterior.collapse_cont` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Exterior.collapse_injective` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Exterior.knot_iff` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Exterior.onto_sphere` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Exterior.regular` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Model.bodies` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Model.boundary_data` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Model.curve_smooth` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Model.energy_bound` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Model.longitude_closed` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Model.no_ball` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Model.orientation` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Planar.degree_plane` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Trefoil.complementHomeo` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Trefoil.exteriorHomeo` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.Trefoil.longitude_no_disc` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.bad_test` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.build_family` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.circleLength_le` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.coarea_lemma` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.connected_preimage` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.cylinder_coarea_data` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.datum_not_injOn` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.exists_disc_lift` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.extension_connected` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.extension_image` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.exterior_fibres` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.family_estimates` | 16, 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.family_to_body` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.gap_of_pinch` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.globalField_removable` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.gradient_pasting` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.homeomorphism_energy` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.jacobian_bounds` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.jacobian_essInf` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.lemma_6_1` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.lemma_6_2` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.lemma_6_2_any` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.lemma_monotone_i` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.measure_eq_of_product_tests` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.model_cases` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.model_conditions` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.model_invariance` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.model_stationarity` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.model_stress_products` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.near_min_of_pinch` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.no_bounded_circle_jac` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.no_gap_boundary_values` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.no_gap_stress` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.not_round` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.pinch_from_obstruction` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.proposition_3_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.proposition_4_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.reference_map` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.remark_stress` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.second_model_range` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.sector_bilipschitz_chart_energy` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.sector_box_energy` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.sector_global_energy` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.short_preimage` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.short_preimages` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.singular_divergence` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.sphereCell.complement` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.theorem_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.uniform_pinch` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.volume_circleLength` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Elastic.zero_wedge` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
