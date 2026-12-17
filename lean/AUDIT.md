# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 19.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `TateVolochCp.lemma_3_1_big_O` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.lemma_3_1_distinct_valuations` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.lemma_6_2_levelwise` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.lemma_6_2_uniform_stabilizer` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.prop_4_2_no_ties` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.prop_4_2_saturated_sublattice` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.prop_6_3_point` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.prop_6_3_specializations_stable` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.prop_6_3_torsion_differences` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec1_1_theorem_A_from_B` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec2_1_primitive_expression` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec2_1_sparse_tendsto_zero` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec2_1_sparse_vector_space` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec3_2_exponent_trichotomy` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec5_depth_tendsto` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec6_1_ghost_term` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec7_1_period_box` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec7_1_period_kernel` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec7_1_reduce_periods` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec8_1_algebraic_independence` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec8_1_completion_extension` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec8_1_field_automorphism` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec8_1_unit_replacement_value` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `TateVolochCp.sec8_rational_saturated_sublattice` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
