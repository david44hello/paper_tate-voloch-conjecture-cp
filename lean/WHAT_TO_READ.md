# What to read

This folder proves in Lean 4, with Lean's mathematical library (Mathlib), 24 steps of the proofs of the paper. They come from §1.1 (the deduction of the distance bound (1) from Theorem B), §2.1, Lemma 3.1, §3.2, Proposition 4.2, §5, §6.1, Lemma 6.2, Proposition 6.3, §7.1 and §8.1. Theorems A and B themselves are not formalized. They concern semiabelian varieties over ℂ_p, their Berkovich analytifications, Raynaud uniformization and the tilt of their multiplication towers, and this folder does not construct these objects.

Each step is stated in the generality in which the paper uses it. A geometric fact that the step only uses is an explicit hypothesis of its Lean theorem. One theorem, `prop_6_3_point`, also takes a published result as an explicit hypothesis: Theorem 3.6(a) of Pink and Rössler (see below). The Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The statements are in [TateVolochCp/Paper/Statements.lean](TateVolochCp/Paper/Statements.lean) and the shared definitions in [TateVolochCp/Defs.lean](TateVolochCp/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

- `IsSparse L p x` is (3): along the filter L, the rational sequence x equals a finite sum Σ_j b_j p^{e_{j,n}} with b_j ∈ ℚ and integer exponents e_{j,n} → −∞. The empty sum is allowed.
- `divisionHull F M` is (2): V_M = ⋃_{j ≥ 0} F^{−j} M, for an automorphism F of an abelian group and a subgroup M.

## Proved

- `sec1_1_theorem_A_from_B` (§1.1, the deduction of (1) from Theorem B). Suppose the following hold:
  - the closure of the set T of torsion points is compact;
  - each point x of the closure has a continuous projection sending x to the image of a torsion point, and every torsion point with that image lies in the locus of x;
  - projected torsion is discrete at its own points;
  - the locus of a point of X lies in X;
  - the distance d to X is continuous on the closure and positive at every point of the closure outside X.

  Then there is c > 0 with d ≥ c at every torsion point outside X. The paper obtains these hypotheses from Theorem B.
- `sec2_1_sparse_vector_space`, `sec2_1_sparse_tendsto_zero` (§2.1, after (3)): zero is sparse, sums and rational multiples of sparse sequences are sparse, and for p ≥ 2 every sparse sequence tends to zero.
- `sec2_1_primitive_expression` (§2.1, after (2)): for a subgroup M with F M ⊆ M, every nonzero x ∈ V_M has exactly one expression x = F^h w with h ∈ ℤ and w ∈ M ∖ F M. The depth ℓ of §2 enters through the facts that this step uses:
  - ℓ is infinite exactly at 0;
  - ℓ(Fz) = q·ℓ(z) with q > 1;
  - ℓ is bounded below on M by a positive constant.
- `lemma_3_1_distinct_valuations`, `lemma_3_1_big_O` (proof of Lemma 3.1): for integer exponents h_{j,n} with gaps h_{j+1,n} − h_{j,n} → +∞ and q > 1, a nonzero real vector d gives |Σ_j d_j q^{h_{j,n}}| ≥ c·q^{h_{1,n}} eventually. So distinct valuation vectors give valuations separated by a positive multiple of s_{1,n}. Every d gives the bound O(q^{h_{r,n}}).
- `sec3_2_exponent_trichotomy` (§3.2): along an ultrafilter, an integer sequence is eventually a fixed integer, or tends to +∞, or tends to −∞.
- `prop_4_2_saturated_sublattice`, `prop_4_2_no_ties` (proof of Proposition 4.2):
  - the characters m with ⟨m, r_n⟩ sparse form a saturated sublattice;
  - suppose no nonzero character has a sparse pairing. Then two terms with sparse coefficient valuations and distinct exponent vectors have distinct valuations along the ultrafilter.
- `sec5_depth_tendsto` (§5, after (12)): if d_0 > 0 and d_{m+1} ≥ min(d_m + 1, 2d_m), then d_m → ∞.
- `sec6_1_ghost_term` (§6.1): in any commutative ring, if p divides x − y, then p^{a+1} divides p^i x^{p^{a−i}} − p^i y^{p^{a−i}} for i ≤ a.
- `lemma_6_2_levelwise` (Lemma 6.2, (16)): W_i + [N] H[p^i](k) = W_i at every level, with N = [Γ : L]!. Its inputs are hypotheses:
  - each geometric fiber is identified with the finite group H[p^i](k), based at the signed sum of lifts;
  - a group Γ (the absolute Galois group) acts transitively on each fiber;
  - L is a subgroup of finite index whose images of the base point preserve W_i.
- `lemma_6_2_uniform_stabilizer`, `prop_6_3_specializations_stable`, `prop_6_3_torsion_differences` (proof of Proposition 6.3):
  - [N]u stabilizes the set of towers for every tower u with level zero 0;
  - such a translation stabilizes the closure of the specializations c + φ(z);
  - if that closure has finite stabilizer and every point of H has finite order, any two specializations differ by a torsion point.
- `prop_6_3_point` (end of the proof of Proposition 6.3): an irreducible closure with finite stabilizer, of a set whose points differ from one of them by torsion, is that single point. This is proved given Theorem 3.6(a) of Pink and Rössler (see below).
- `sec7_1_reduce_periods`, `sec7_1_period_box` (§7.1, (19)): subtracting integral combinations of the periods gives [n]Q′ = Σ_j b_j δ_j with 0 ≤ b_j < n and the same image. Each coordinate t of the tropicalization then satisfies |t(Q′)| ≤ Σ_j |t(δ_j)|.
- `sec7_1_period_kernel` (§7.1, (20)): let s be a section of tropicalization. Then e_P = Q − s(trop Q) and each δ_j − s(trop δ_j) have tropicalization zero, and [n] e_P = Σ_j a_j (δ_j − s(trop δ_j)).
- `sec8_rational_saturated_sublattice` (§8): the m ∈ ℤ^d with ⟨m, r_∞⟩ ∈ ℚ form a saturated sublattice.
- `sec8_1_algebraic_independence` (§8.1): take a subfield whose nonzero elements have rational valuations, and elements whose valuations are linearly independent modulo ℚ. Those elements are algebraically independent over the subfield.
- `sec8_1_field_automorphism` (§8.1): under the same hypotheses, replacing each u_i by α_i u_i, with α_i of valuation zero in the subfield, defines an automorphism of the generated field. The automorphism fixes the subfield and preserves the given valuation of every element.
- `sec8_1_completion_extension` (§8.1): let a normed field have its norm determined by its valuation. Then a valuation-preserving ring automorphism of it extends to an isometric ring automorphism of the completion.
- `sec8_1_unit_replacement_value` (§8.1): take a nonempty finite sum of nonzero terms with distinct values. Replacing each term by one of the same value keeps the sum nonzero, with the same value.

## The published result taken as a hypothesis

`prop_6_3_point` takes Theorem 3.6(a) of R. Pink and D. Rössler, *On ψ-invariant subvarieties of semiabelian varieties and the Manin–Mumford conjecture*, J. Algebraic Geom. 13 (2004), 771–798, as its explicit hypothesis `hMM`. The hypothesis is used in a weaker form: a closed irreducible set in which the torsion points are dense lies in a translate of its stabilizer. The cited theorem says that such a subvariety, in characteristic zero, is a translate of the identity component of its stabilizer.

## Not formalized

The following are not formalized:

- Theorems A and B as stated;
- in §1.1, the torsion-freeness of a small ball and the reduction to the finite-stabilizer assertion;
- the formal points, the depth and the ℤ_p-module M of §2;
- Theorem 2.1 apart from the steps above, and the rest of §§3.2–3.4;
- the field K_* and Lemma 4.1 in §4;
- the tilt comparison (10)–(12) and Lemma 5.1 in §5;
- the embedding of W(L), the value group and (14) in §6.1;
- Proposition 6.1;
- the Galois orbit count of Lemma 6.2;
- the density of specializations in Proposition 6.3;
- Raynaud uniformization (18) and the compactness of boxes in §7;
- (21) and (22) in §8;
- in §8.1, the equality of Berkovich points and the final contradiction.

[CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what is outside the formalization.

## Where Lean takes another route

- `sec1_1_theorem_A_from_B` uses a minimum over a compact set instead of an ultrafilter limit of a sequence of torsion points.
- `lemma_6_2_levelwise` and `lemma_6_2_uniform_stabilizer` bound the index of the stabilizer by the index of L through an orbit count for a transitive action. The printed proof compares orbit sizes over the function fields k(H)(t) and M. `[Γ : L]!` plays the role of the printed N = D_0!.

## Comparing the statements

The folder [comparator](../comparator) includes two files:

- `Challenge.lean`, which states the 24 theorems of `TateVolochCp/Paper/Statements.lean` with their proofs left open;
- `comparator.json`, which lists those theorems and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`.

`lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement, using only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
