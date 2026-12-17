-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Factorial.Basic

/-! The uniform multiplier for the geometric division fibers of Lemma 6.2. -/

public section

namespace TateVoloch

open MulAction

/-- Restriction to a subgroup of finite index shrinks an orbit by at most
the index. The acting group can be infinite. -/
theorem orbit_restriction_bound {Γ Ω : Type*} [Group Γ] [MulAction Γ Ω]
    [Finite Ω] [IsPretransitive Γ Ω] (L : Subgroup Γ) (hL : 0 < L.index) (x : Ω) :
    Nat.card Ω ≤ (orbit L x).ncard * L.index := by
  have hs : (stabilizer Γ x).index ≠ 0 := by
    rw [index_stabilizer_of_transitive]
    let _ : Nonempty Ω := ⟨x⟩
    exact Nat.card_pos.ne'
  have h := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Subgroup.index_inf_ne_zero hs hL.ne'))
    (Subgroup.index_dvd_of_le inf_le_left)
  rw [Subgroup.index_inf, Subgroup.relIndex, stabilizer_subgroupOf,
      index_stabilizer L x, index_stabilizer_of_transitive Γ x] at h
  exact h

/-- Identify a geometric fiber with its finite translation group by choosing
the signed sum of lifts as the origin. A transitive permutation action suffices,
even if the morphism producing the fiber is inseparable. -/
theorem orbit_stabilizer_index_bound {Γ T : Type*} [Group Γ] [AddCommGroup T]
    [Finite T] [MulAction Γ T] [IsPretransitive Γ T]
    (L : Subgroup Γ) (hL : 0 < L.index) (I : AddSubgroup T)
    (hpres : ∀ σ : L, σ • (0 : T) ∈ I) :
    I.index ≤ L.index := by
  have horb : orbit L (0 : T) ⊆ (I : Set T) := by
    rintro _ ⟨σ, rfl⟩
    exact hpres σ
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := I))
  have hcard : Nat.card I = (I : Set T).ncard := Nat.card_coe_set_eq (I : Set T)
  rw [I.index_mul_card, Nat.mul_comm L.index, hcard]
  exact (orbit_restriction_bound L hL (0 : T)).trans
    (Nat.mul_le_mul_right L.index (Set.ncard_le_ncard horb))

/-- A common bound on the indices gives one integer at all levels. -/
theorem factorial_smul_mem {T : Type*} [AddCommGroup T] [Finite T]
    (I : AddSubgroup T) {D : ℕ} (hI : I.index ≤ D) (u : T) :
    D.factorial • u ∈ I := by
  have hi : 0 < I.index := Nat.pos_of_ne_zero fun h => by
    have hcard := I.index_mul_card
    rw [h, zero_mul] at hcard
    exact Nat.card_pos.ne hcard
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hi hI
  rw [hk, Nat.mul_comm, mul_smul]
  exact I.nsmul_mem (I.nsmul_index_mem u) k

end TateVoloch
