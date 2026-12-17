-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Valuation.Basic

/-! Unique leading terms in finite Laurent sums. Mathlib valuations
use the multiplicative convention, so the dominant value is the largest. -/

public section

namespace TateVoloch

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- A tie between distinct Laurent terms would put the value of the
quotient of their monomials in the coefficient value group. -/
theorem no_laurent_tie (v : Valuation K Γ) (s : Finset ι) (a u : ι → K)
    (Δ : Set Γ) (ha : ∀ i ∈ s, a i ≠ 0) (hu : ∀ i ∈ s, u i ≠ 0)
    (hcoeff : ∀ i ∈ s, ∀ j ∈ s, v (a i) / v (a j) ∈ Δ)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v (u i) / v (u j) ∉ Δ) :
    Set.InjOn (fun i => v (a i * u i)) (s : Set ι) := by
  intro i hi j hj he
  by_contra hne
  apply hind i hi j hj hne
  have hr : v (u i) / v (u j) = v (a j) / v (a i) := by
    apply (div_eq_div_iff (v.ne_zero_iff.mpr (hu j hj)) (v.ne_zero_iff.mpr (ha i hi))).mpr
    rw [mul_comm (v (u i)), ← map_mul, ← map_mul]
    exact he
  rw [hr]
  exact hcoeff j hj i hi

/-- For a sum with distinct term values, changing every term by a unit
of value one leaves the value of the whole sum unchanged. -/
theorem laurent_unit_isometry (v : Valuation K Γ) (s : Finset ι) (f g : ι → K)
    (hs : s.Nonempty) (hne : ∀ i ∈ s, f i ≠ 0)
    (hinj : Set.InjOn (fun i => v (f i)) (s : Set ι))
    (hsame : ∀ i ∈ s, v (g i) = v (f i)) :
    (∑ i ∈ s, f i) ≠ 0 ∧ v (∑ i ∈ s, g i) = v (∑ i ∈ s, f i) := by
  classical
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => v (f i)) hs
  have hlt : ∀ i ∈ s \ {j}, v (f i) < v (f j) := by
    intro i hi
    obtain ⟨his, hij⟩ := Finset.mem_sdiff.mp hi
    exact lt_of_le_of_ne (hmax i his) (fun he => hij (Finset.mem_singleton.mpr (hinj his hj he)))
  have hlt' : ∀ i ∈ s \ {j}, v (g i) < v (g j) := by
    intro i hi
    rw [hsame i (Finset.mem_sdiff.mp hi).1, hsame j hj]
    exact hlt i hi
  rw [← v.ne_zero_iff, v.map_sum_eq_of_lt hj hlt, v.map_sum_eq_of_lt hj hlt']
  exact ⟨v.ne_zero_iff.mpr (hne j hj), hsame j hj⟩

end TateVoloch
