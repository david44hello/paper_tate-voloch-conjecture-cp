-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.ConstMulAction

/-! Translation of a family of specializations and its closure. -/

public section
namespace TateVoloch
open scoped Pointwise

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    [TopologicalSpace G] [ContinuousConstVAdd G G]

/-- A translation preserving the indexing set preserves the closure of
the corresponding specializations. Only translations need be continuous. -/
theorem specializations_stable (S : Set A) (φ : A →+ G) (c : G) {u : A}
    (hu : u ∈ AddAction.stabilizer A S) :
    φ u ∈ AddAction.stabilizer G (closure ((fun z => c + φ z) '' S)) := by
  rw [AddAction.mem_stabilizer_iff, ← closure_vadd]
  congr 1
  have ht : φ u +ᵥ ((fun z => c + φ z) '' S) =
      (fun z => c + φ z) '' (u +ᵥ S) := by
    rw [← Set.image_vadd, ← Set.image_vadd, Set.image_image, Set.image_image]
    apply Set.image_congr
    intro z _
    change φ u + (c + φ z) = c + φ (u + z)
    rw [map_add, add_left_comm]
  rw [ht, AddAction.mem_stabilizer_iff.mp hu]

omit [TopologicalSpace G] [ContinuousConstVAdd G G] in
/-- In a finite translation stabilizer, every translation has finite order. -/
theorem torsion_of_multiple_in_finite_subgroup (H : AddSubgroup G) [Finite H]
    {n : ℕ} (hn : 0 < n) {x : G} (hx : n • x ∈ H) : IsOfFinAddOrder x := by
  obtain ⟨m, hm, he⟩ := (isOfFinAddOrder_of_finite (⟨n • x, hx⟩ : H)).exists_nsmul_eq_zero
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_smul]
  exact congrArg H.subtype he

/-- Proposition 6.3, the torsion step. Here A is the group of compatible
towers in the connected subgroup after shifting by a chosen tower, and
level is the projection to level zero. -/
theorem specialized_difference_torsion {B : Type*} [AddCommGroup B]
    (S : Set A) (φ : A →+ G) (c : G) (level : A →+ B)
    {N : ℕ} (hN : 0 < N)
    (hstable : ∀ u, level u = 0 → N • u ∈ AddAction.stabilizer A S)
    (hfin : Finite (AddAction.stabilizer G (closure ((fun z => c + φ z) '' S))))
    {z z₀ : A} (htor : IsOfFinAddOrder (level (z - z₀))) :
    IsOfFinAddOrder ((c + φ z) - (c + φ z₀)) := by
  obtain ⟨m, hm, he⟩ := htor.exists_nsmul_eq_zero
  have hs := hstable (m • (z - z₀)) (by rwa [map_nsmul])
  have ht := specializations_stable S φ c hs
  rw [map_nsmul, map_nsmul, map_sub, ← mul_smul] at ht
  rw [add_sub_add_left_eq_sub]
  exact torsion_of_multiple_in_finite_subgroup _ (Nat.mul_pos hN hm) ht

end TateVoloch
