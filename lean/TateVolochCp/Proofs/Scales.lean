-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith

/-! The last nonzero scale dominates a finite linear combination. -/

public section

namespace TateVolochCp.Proofs

open Filter Topology

/-- A geometric progression tends to zero at the negative end of the integers. -/
theorem decay_zpow {ι : Type*} {L : Filter ι} {e : ι → ℤ}
    (he : Tendsto e L atBot) {q : ℝ} (hq : 1 < q) :
    Tendsto (fun n => q ^ e n) L (𝓝 0) := by
  have h : Tendsto (fun n => q ^ (-e n)) L atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq).eventually
      (eventually_ge_atTop b)).exists
    filter_upwards [he.eventually (eventually_le_atBot (-(k : ℤ)))] with n hn
    have hkn : (k : ℤ) ≤ -e n := by omega
    exact le_trans hk (by simpa using zpow_le_zpow_right₀ hq.le hkn)
  simpa only [Function.comp_def, zpow_neg, inv_inv] using tendsto_inv_atTop_zero.comp h

private theorem scales_monotone {ι : Type*} {L : Filter ι} {r : ℕ}
    (h : Fin (r + 1) → ι → ℤ)
    (hgap : ∀ j : Fin r, Tendsto (fun n => h j.succ n - h j.castSucc n) L atTop) :
    ∀ᶠ n in L, Monotone (fun j => h j n) := by
  simp only [Fin.monotone_iff_le_succ, eventually_all]
  intro j
  filter_upwards [(hgap j).eventually (eventually_ge_atTop 0)] with n hn
  exact sub_nonneg.mp hn

/-- Normalize by the last contributing scale. Every earlier term vanishes
in the limit, no matter how slowly adjacent gaps diverge. -/
theorem normalized_scale_sum {ι : Type*} {L : Filter ι} {r : ℕ}
    (h : Fin (r + 1) → ι → ℤ)
    (hgap : ∀ j : Fin r, Tendsto (fun n => h j.succ n - h j.castSucc n) L atTop)
    {q : ℝ} (hq : 1 < q) (d : Fin (r + 1) → ℝ)
    (k : Fin (r + 1)) (hlast : ∀ j, d j ≠ 0 → j ≤ k) :
    Tendsto (fun n => (∑ j, d j * q ^ h j n) / q ^ h k n) L (𝓝 (d k)) := by
  have hq0 := zero_lt_one.trans hq
  let f (j : Fin (r + 1)) (n : ι) := d j * q ^ h j n / q ^ h k n
  have ht (j) : Tendsto (f j) L (𝓝 (if j = k then d j else 0)) := by
    by_cases hj : j = k
    · subst j
      simpa [f, (zpow_pos hq0 _).ne'] using
        (tendsto_const_nhds (x := d k) (f := L))
    simp only [hj, ↓reduceIte]
    by_cases hd : d j = 0
    · simpa [f, hd] using (tendsto_const_nhds (x := (0 : ℝ)) (f := L))
    have hjk := lt_of_le_of_ne (hlast j hd) hj
    have hjr : j.val < r := by omega
    let i : Fin r := j.castLT hjr
    have hi : i.castSucc = j := Fin.castSucc_castLT j hjr
    have hik : i.succ ≤ k := Fin.castSucc_lt_iff_succ_le.mp (hi.symm ▸ hjk)
    have hdiff : Tendsto (fun n => h j n - h k n) L atBot := by
      refine tendsto_atBot.2 fun b => ?_
      filter_upwards [(hgap i).eventually (eventually_ge_atTop (-b)),
        scales_monotone h hgap] with n hn hm
      rw [hi] at hn
      have hk : h i.succ n ≤ h k n := hm hik
      omega
    simpa only [f, zpow_sub₀ hq0.ne', ← mul_div_assoc, mul_zero] using
      (decay_zpow hdiff hq).const_mul (d j)
  simpa only [f, Finset.sum_ite_eq', Finset.mem_univ, ite_true, div_eq_mul_inv, Finset.sum_mul] using
    (tendsto_finsetSum (f := f) (a := fun j => if j = k then d j else 0)
      Finset.univ (fun j _ => ht j))

/-- Distinct valuations remain separated by a multiple of the first scale. -/
theorem lemma_3_1_distinct_valuations {ι : Type*} (L : Filter ι) {r : ℕ}
    (h : Fin (r + 1) → ι → ℤ)
    (hgap : ∀ j : Fin r, Tendsto (fun n => h j.succ n - h j.castSucc n) L atTop)
    {q : ℝ} (hq : 1 < q) (d : Fin (r + 1) → ℝ) (hd : d ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in L, c * q ^ h 0 n ≤ |∑ j, d j * q ^ h j n| := by
  classical
  let s := Finset.univ.filter fun j => d j ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := s.max' hs
  have hk : d k ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have ht := normalized_scale_sum h hgap hq d k
    (fun j hj => s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  have hc := abs_pos.mpr hk
  refine ⟨|d k| / 2, half_pos hc, ?_⟩
  filter_upwards [ht.abs.eventually_const_lt (half_lt_self hc), scales_monotone h hgap]
    with n hn hm
  have hp := zpow_pos (zero_lt_one.trans hq) (h k n)
  rw [abs_div, abs_of_pos hp, lt_div_iff₀ hp] at hn
  exact le_trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le
    (show h 0 n ≤ h k n from hm (Fin.zero_le k))) (half_pos hc).le) hn.le

/-- The finite sum is bounded by the last scale times the sum of absolute coefficients. -/
theorem lemma_3_1_big_O {ι : Type*} (L : Filter ι) {r : ℕ} (h : Fin (r + 1) → ι → ℤ)
    (hgap : ∀ j : Fin r, Tendsto (fun n => h j.succ n - h j.castSucc n) L atTop)
    {q : ℝ} (hq : 1 < q) (d : Fin (r + 1) → ℝ) :
    ∃ C : ℝ, ∀ᶠ n in L, |∑ j, d j * q ^ h j n| ≤ C * q ^ h (Fin.last r) n := by
  refine ⟨∑ j, |d j|, ?_⟩
  filter_upwards [scales_monotone h hgap] with n hn
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_pos (zpow_pos (zero_lt_one.trans hq) _)]
  exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq.le (hn (Fin.le_last j))) (abs_nonneg _)

end TateVolochCp.Proofs
