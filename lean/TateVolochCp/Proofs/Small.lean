-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.NumberTheory.Basic
public import Mathlib.Tactic.Linarith

/-!
# Short steps

Proofs for §3.2 (integer exponents along an ultrafilter), §5 (the depth bound `d_m → ∞`) and §6.1
(the ghost-polynomial congruence).
-/

@[expose] public section

open Filter Topology

namespace TateVolochCp.Proofs

theorem sec3_2_exponent_trichotomy {ι : Type*} (U : Ultrafilter ι) (a : ι → ℤ) :
    (∃ k : ℤ, ∀ᶠ n in (U : Filter ι), a n = k) ∨ Tendsto a (U : Filter ι) atTop ∨
      Tendsto a (U : Filter ι) atBot := by
  by_cases hk : ∃ k : ℤ, ∀ᶠ n in (U : Filter ι), a n = k
  · exact Or.inl hk
  simp only [not_exists] at hk
  have hne : ∀ k : ℤ, ∀ᶠ n in (U : Filter ι), a n ≠ k := fun k =>
    Ultrafilter.eventually_not.mpr (hk k)
  have hfin : ∀ s : Finset ℤ, ∀ᶠ n in (U : Filter ι), a n ∉ s := by
    intro s
    have hall := (Filter.eventually_all_finset s).mpr (fun k _ => hne k)
    filter_upwards [hall] with n hn hmem
    exact hn _ hmem rfl
  right
  have hsign : ∀ᶠ n in (U : Filter ι), 0 ≤ a n ∨ a n < 0 :=
    Eventually.of_forall fun n => le_or_gt 0 (a n)
  rcases Ultrafilter.eventually_or.mp hsign with h0 | h0
  · left
    rw [tendsto_atTop]
    intro N
    filter_upwards [h0, hfin (Finset.Ico 0 N)] with n hn hn'
    by_contra hlt
    exact hn' (Finset.mem_Ico.mpr ⟨hn, not_le.mp hlt⟩)
  · right
    rw [tendsto_atBot]
    intro N
    filter_upwards [h0, hfin (Finset.Ico (N + 1) 0)] with n hn hn'
    by_contra hlt
    have hlt' := not_le.mp hlt
    exact hn' (Finset.mem_Ico.mpr ⟨by omega, hn⟩)

theorem sec5_depth_tendsto {d : ℕ → ℝ} (hd0 : 0 < d 0)
    (hstep : ∀ m, min (d m + 1) (2 * d m) ≤ d (m + 1)) : Tendsto d atTop atTop := by
  set c := min 1 (d 0) with hc
  have hcpos : 0 < c := lt_min one_pos hd0
  have hbound : ∀ m : ℕ, d 0 + m * c ≤ d m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmc : 0 ≤ (m : ℝ) * c := mul_nonneg (Nat.cast_nonneg m) hcpos.le
      have hdm : d 0 ≤ d m := by linarith
      have h1 : d m + c ≤ d m + 1 := by linarith [min_le_left 1 (d 0)]
      have h2 : d m + c ≤ 2 * d m := by linarith [min_le_right 1 (d 0)]
      have h3 : d m + c ≤ min (d m + 1) (2 * d m) := le_min h1 h2
      have h4 := hstep m
      push_cast
      linarith
  refine tendsto_atTop_mono hbound ?_
  exact tendsto_atTop_add_const_left _ (d 0) ((tendsto_natCast_atTop_atTop).atTop_mul_const hcpos)

theorem sec6_1_ghost_term {R : Type*} [CommRing R] (p : ℕ) {a i : ℕ} (hi : i ≤ a) {x y : R}
    (hxy : (p : R) ∣ x - y) :
    (p : R) ^ (a + 1) ∣ (p : R) ^ i * x ^ p ^ (a - i) - (p : R) ^ i * y ^ p ^ (a - i) := by
  have h := dvd_sub_pow_of_dvd_sub hxy (a - i)
  rw [← mul_sub]
  have he : a + 1 = i + (a - i + 1) := by omega
  rw [he, pow_add]
  exact mul_dvd_mul_left _ h

end TateVolochCp.Proofs
