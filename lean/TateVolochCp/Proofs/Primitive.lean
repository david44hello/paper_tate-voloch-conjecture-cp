-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TateVolochCp.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Int.LeastGreatest

/-! The primitive representative of a point in the division hull. -/

public section

namespace TateVolochCp.Proofs

open Filter Topology

section
variable {U : Type*} [AddCommGroup U] (F : U ≃+ U)

/-- Iterate the depth scaling identity. -/
private theorem iterate_depth (ℓ : U → ENNReal) (q : ENNReal)
    (hℓF : ∀ z, ℓ (F z) = q * ℓ z) (n : ℕ) (w : U) :
    ℓ ((F.toEquiv ^ n) w) = q ^ n * ℓ w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ℓ (F _) = _
    rw [hℓF, ih, pow_succ', mul_assoc]

/-- A larger exponent forces the point at the smaller exponent to lie
in the image under F of the subgroup. -/
private theorem larger_exponent (M : AddSubgroup U) (hFM : ∀ z ∈ M, F z ∈ M)
    {j k : ℤ} (hjk : j < k) {v w : U} (hw : w ∈ M)
    (he : (F.toEquiv ^ j) v = (F.toEquiv ^ k) w) : ∃ z ∈ M, F z = v := by
  have hpow (n : ℕ) : (F.toEquiv ^ n) w ∈ M := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hFM _ ih
  let n := (k - j - 1).toNat
  refine ⟨_, hpow n, ?_⟩
  apply (F.toEquiv ^ j : Equiv.Perm U).injective
  rw [he, show k = j + (1 + (n : ℤ)) by dsimp [n]; omega,
      zpow_add, zpow_add, zpow_one, zpow_natCast, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rfl

end

/-- Choose the largest integer exponent among all representations. Existence
of an upper bound follows from the finite depth of a nonzero point. -/
theorem sec2_1_primitive_expression {U : Type*} [AddCommGroup U] (F : U ≃+ U)
    (M : AddSubgroup U) (hFM : ∀ z ∈ M, F z ∈ M)
    (ℓ : U → ENNReal) (hℓ0 : ∀ z, ℓ z = ⊤ ↔ z = 0)
    (q : ENNReal) (hq1 : 1 < q) (_hqtop : q ≠ ⊤) (hℓF : ∀ z, ℓ (F z) = q * ℓ z)
    (c : ENNReal) (hc : 0 < c) (hcM : ∀ z ∈ M, c ≤ ℓ z) :
    ∀ x ∈ divisionHull F M, x ≠ 0 →
      ∃! hw : ℤ × U, hw.2 ∈ M ∧ (∀ z ∈ M, F z ≠ hw.2) ∧ x = (F.toEquiv ^ hw.1) hw.2 := by
  -- The geometric argument only uses the lower bound on q.
  rintro x ⟨n, hn⟩ hx
  let P : ℤ → Prop := fun j => ∃ w ∈ M, x = (F.toEquiv ^ j) w
  have hP : P (-(n : ℤ)) := by
    refine ⟨_, hn, ?_⟩
    rw [zpow_neg, zpow_natCast, ← Equiv.Perm.mul_apply, inv_mul_cancel]
    rfl
  have hfinite : ℓ x < ⊤ := lt_top_iff_ne_top.mpr (mt (hℓ0 x).mp hx)
  have hlim : Tendsto (fun m : ℕ => q ^ m * c) atTop (𝓝 ⊤) := by
    have hpow := ENNReal.tendsto_pow_atTop_nhds_top_iff.mpr hq1
    simpa only [ENNReal.top_mul hc.ne'] using ENNReal.Tendsto.mul hpow
      (Or.inl ENNReal.top_ne_zero) (tendsto_const_nhds (x := c)) (Or.inl hc.ne')
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hlim.eventually_const_lt hfinite)
  have hbd : ∀ j, P j → j ≤ (b : ℤ) := by
    rintro j ⟨w, hw, he⟩
    by_contra! hj
    have hj' : j = (j.toNat : ℤ) := by omega
    rw [hj', zpow_natCast] at he
    have hgt := hb j.toNat (by omega)
    apply hgt.not_ge
    rw [he, iterate_depth F ℓ q hℓF]
    exact mul_le_mul_right (hcM w hw) _
  obtain ⟨k, ⟨w, hw, he⟩, hk⟩ := Int.exists_greatest_of_bdd
    (P := P) ⟨_, hbd⟩ ⟨_, hP⟩
  refine ⟨(k, w), ⟨hw, ?_, he⟩, ?_⟩
  · intro z hz hzw
    have hk' : P (k + 1) := by
      refine ⟨z, hz, ?_⟩
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact he.trans (congrArg (F.toEquiv ^ k : Equiv.Perm U) hzw.symm)
    exact (lt_add_one k).not_ge (hk _ hk')
  · rintro ⟨j, v⟩ ⟨hv, hprim, hev⟩
    change x = (F.toEquiv ^ j) v at hev
    have hj := hk j ⟨v, hv, hev⟩
    have heq : j = k := by
      by_contra hne
      obtain ⟨z, hz, h⟩ := larger_exponent F M hFM
        (lt_of_le_of_ne hj hne) hw (hev.symm.trans he)
      exact hprim z hz h
    subst j
    exact Prod.ext rfl ((F.toEquiv ^ k : Equiv.Perm U).injective (hev.symm.trans he))

end TateVolochCp.Proofs
