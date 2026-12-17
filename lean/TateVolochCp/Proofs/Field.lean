-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TateVolochCp.Proofs.Independence
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-! The valuation-preserving field automorphisms of the independent torus coordinates. -/

public section

namespace TateVolochCp.Proofs

open MvPolynomial IntermediateField

section
variable {D K : Type*} [Field D] [Field K] [Algebra D K] {ι : Type*}
    {u w : ι → K}

private theorem field_variable (hI : AlgebraicIndependent D u) (i : ι) :
    (⟨u i, IntermediateField.subset_adjoin D _ (Set.mem_range_self i)⟩ :
      IntermediateField.adjoin D (Set.range u)) =
    hI.aevalEquivField (algebraMap _ _ (X i : MvPolynomial ι D)) := by
  apply Subtype.ext
  rw [hI.aevalEquivField_algebraMap_apply_coe, aeval_X]

private theorem field_fraction (hI : AlgebraicIndependent D u)
    (P Q : MvPolynomial ι D) :
    (hI.aevalEquivField (algebraMap _ _ P / algebraMap _ _ Q) : K) =
      aeval u P / aeval u Q := by
  rw [map_div₀, IntermediateField.coe_div, hI.aevalEquivField_algebraMap_apply_coe,
    hI.aevalEquivField_algebraMap_apply_coe]

private theorem valuation_agreement (v : AddValuation K (WithTop ℝ))
    (hI : AlgebraicIndependent D u) (hJ : AlgebraicIndependent D w)
    (hp : ∀ P : MvPolynomial ι D, v (aeval w P) = v (aeval u P))
    (a : FractionRing (MvPolynomial ι D)) :
    v (hJ.aevalEquivField a : K) = v (hI.aevalEquivField a : K) := by
  obtain ⟨P, Q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι D) a
  rw [field_fraction hJ, field_fraction hI, v.map_div, v.map_div, hp, hp]

private theorem coe_equiv_of_eq {S T : IntermediateField D K} (heq : S = T) (x : S) :
    (IntermediateField.equivOfEq heq x : K) = (x : K) := rfl

private theorem valuation_equiv (v : AddValuation K (WithTop ℝ))
    (hI : AlgebraicIndependent D u) (hJ : AlgebraicIndependent D w)
    (hp : ∀ P : MvPolynomial ι D, v (aeval w P) = v (aeval u P))
    (heq : IntermediateField.adjoin D (Set.range w) = IntermediateField.adjoin D (Set.range u)) :
    ∃ e : ↥(IntermediateField.adjoin D (Set.range u)) ≃ₐ[D]
        ↥(IntermediateField.adjoin D (Set.range u)),
      (∀ i, (e ⟨u i, IntermediateField.subset_adjoin D _ (Set.mem_range_self i)⟩ : K) =
        w i) ∧ ∀ x, v (e x : K) = v (x : K) := by
  let e := (hI.aevalEquivField.symm.trans hJ.aevalEquivField).trans
    (IntermediateField.equivOfEq heq)
  have he (a : FractionRing (MvPolynomial ι D)) :
      (e (hI.aevalEquivField a) : K) = (hJ.aevalEquivField a : K) := by
    unfold e
    rw [AlgEquiv.trans_apply, coe_equiv_of_eq, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  refine ⟨e, ?_, ?_⟩
  · intro i
    rw [field_variable hI, he, hJ.aevalEquivField_algebraMap_apply_coe, aeval_X]
  · intro x
    obtain ⟨a, rfl⟩ := hI.aevalEquivField.surjective x
    rw [he]
    exact valuation_agreement v hI hJ hp a

end

/-- Multiplying each coordinate by an element of the coefficient field
of value zero gives an automorphism of the generated field, fixing the
coefficient field and preserving the valuation on every field element. -/
theorem sec8_1_field_automorphism {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (D : Subfield K) (hD : ∀ c ∈ D, c ≠ 0 → ∃ t : ℚ, v c = ((t : ℝ) : WithTop ℝ))
    {h : ℕ} (u : Fin h → K) (r : Fin h → ℝ) (hu : ∀ i, v (u i) = (r i : WithTop ℝ))
    (hind : ∀ m : Fin h → ℤ, (∃ t : ℚ, ∑ i, (m i : ℝ) * r i = t) → m = 0)
    (α : Fin h → D) (hα : ∀ i, v (α i : K) = 0) :
    ∃ e : ↥(IntermediateField.adjoin D (Set.range u)) ≃ₐ[D]
        ↥(IntermediateField.adjoin D (Set.range u)),
      (∀ i, (e ⟨u i, IntermediateField.subset_adjoin D _ (Set.mem_range_self i)⟩ : K) =
        (α i : K) * u i) ∧ ∀ x, v (e x : K) = v (x : K) := by
  let w (i : Fin h) := (α i : K) * u i
  have hw (i) : v (w i) = (r i : WithTop ℝ) := by
    unfold w
    rw [v.map_mul, hα, zero_add, hu]
  have heq : IntermediateField.adjoin D (Set.range w) =
      IntermediateField.adjoin D (Set.range u) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      exact mul_mem (IntermediateField.algebraMap_mem _ (α i))
        (IntermediateField.subset_adjoin D _ (Set.mem_range_self i))
    · apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨i, rfl⟩
      have hn : (α i : K) ≠ 0 := v.ne_top_iff.mp (by rw [hα]; exact WithTop.zero_ne_top)
      have hs : u i = (α i : K)⁻¹ * w i := (inv_mul_cancel_left₀ hn _).symm
      rw [hs]
      exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ (α i)))
        (IntermediateField.subset_adjoin D _ (Set.mem_range_self i))
  have hI := sec8_1_algebraic_independence v D hD u r hu hind
  have hJ := sec8_1_algebraic_independence v D hD w r hw hind
  apply valuation_equiv v hI hJ _ heq
  intro P
  by_cases hP : P = 0
  · simp [hP]
  exact (dominant_monomial v D u r hD hu hind P hP).2 w hw

end TateVolochCp.Proofs
