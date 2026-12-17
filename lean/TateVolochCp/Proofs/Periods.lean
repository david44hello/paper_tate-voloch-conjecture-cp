-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! Torsion in a quotient by a finitely generated period group. -/

public section
namespace TateVoloch
open Finset

variable {E G ι : Type*} [AddCommGroup E] [AddCommGroup G] [Fintype ι]

/-- Reduce an arbitrary lift modulo the periods, preserving its image. -/
theorem reduce_periods (ρ : E →+ G) (δ : ι → E) (hδ : ∀ j, ρ (δ j) = 0)
    (Q : E) (n : ℤ) (hn : 0 < n) (a : ι → ℤ)
    (hQ : n • Q = ∑ j, a j • δ j) :
    ∃ Q' : E, ∃ b : ι → ℤ, ρ Q' = ρ Q ∧ (∀ j, 0 ≤ b j ∧ b j < n) ∧
      n • Q' = ∑ j, b j • δ j := by
  refine ⟨Q - ∑ j, (a j / n) • δ j, fun j => a j % n, ?_, ?_, ?_⟩
  · simp [map_sum, map_zsmul, hδ]
  · exact fun j => ⟨Int.emod_nonneg (a j) hn.ne', Int.emod_lt_of_pos (a j) hn⟩
  · rw [smul_sub, hQ, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_zsmul, sub_eq_add_neg, ← sub_zsmul,
      sub_eq_of_eq_add (Int.emod_add_mul_ediv (a j) n).symm]

/-- Bound one tropical coordinate by a constant depending only on the periods. -/
theorem period_box (t : E →+ ℝ) (δ : ι → E)
    (Q : E) (n : ℤ) (hn : 0 < n) (a : ι → ℤ)
    (ha : ∀ j, 0 ≤ a j ∧ a j < n) (hQ : n • Q = ∑ j, a j • δ j) :
    |t Q| ≤ ∑ j, |t (δ j)| := by
  have hn' : (0 : ℝ) < n := Int.cast_pos.mpr hn
  apply le_of_mul_le_mul_left _ hn'
  have he := congrArg t hQ
  simp only [map_zsmul, map_sum, zsmul_eq_mul] at he
  rw [← abs_of_pos hn', ← abs_mul, he, abs_of_pos hn', Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (Int.cast_nonneg (ha j).1)]
  exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (ha j).2.le) (abs_nonneg _)

/-- Subtracting the section of tropicalization sends the same period relation
to the integral kernel. -/
theorem period_kernel {R : Type*} [AddCommGroup R] (t : E →+ R)
    (s : R →+ E) (hs : ∀ x, t (s x) = x) (δ : ι → E)
    (Q : E) (n : ℤ) (a : ι → ℤ) (hQ : n • Q = ∑ j, a j • δ j) :
    t (Q - s (t Q)) = 0 ∧ (∀ j, t (δ j - s (t (δ j))) = 0) ∧
      n • (Q - s (t Q)) = ∑ j, a j • (δ j - s (t (δ j))) := by
  refine ⟨by simp [hs], fun j => by simp [hs], ?_⟩
  have he := congrArg (AddMonoidHom.id E - s.comp t) hQ
  rw [map_zsmul, map_sum] at he
  simp only [map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
    AddMonoidHom.comp_apply] at he
  exact he

end TateVoloch
