-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TateVolochCp.Proofs.Orbit
public import TateVolochCp.Proofs.Specialization

/-! From the actions on the geometric fibers to torsion of
specialization differences in Lemma 6.2 and Proposition 6.3. -/

public section
namespace TateVoloch
open scoped Pointwise

variable {A H : Type*} [AddCommGroup A] [AddCommGroup H]

/-- The stabilizer of a family given by conditions on the individual
levels contains each tower stabilizing all those conditions. -/
theorem levelwise_stabilizer (ev : ℕ → A →+ H) (Y : ℕ → Set H) (S : Set A)
    (hS : ∀ z, z ∈ S ↔ ∀ i, ev i z ∈ Y i) (u : A)
    (hu : ∀ i, ev i u ∈ AddAction.stabilizer H (Y i)) :
    u ∈ AddAction.stabilizer A S := by
  rw [AddAction.mem_stabilizer_iff]
  ext z
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, hS, hS]
  apply forall_congr'
  intro i
  change ev i (-u + z) ∈ Y i ↔ _
  rw [map_add, map_neg]
  change -ev i u +ᵥ ev i z ∈ Y i ↔ _
  rw [← Set.mem_vadd_set_iff_neg_vadd_mem, AddAction.mem_stabilizer_iff.mp (hu i)]

variable {Γ : Type*} [Group Γ]

/-- At each level every multiple of a geometric torsion point by the
same factorial preserves the locus. No compatible tower is needed here. -/
theorem levelwise_stabilization (Y : ℕ → Set H)
    (T : ℕ → AddSubgroup H) [∀ i, Finite (T i)]
    [∀ i, MulAction Γ (T i)] [∀ i, MulAction.IsPretransitive Γ (T i)]
    (L : Subgroup Γ) (hL : 0 < L.index)
    (hpres : ∀ i (σ : L), (↑(σ • (0 : T i)) : H) ∈ AddAction.stabilizer H (Y i)) :
    ∀ i (u : T i), (L.index.factorial • (u : H)) +ᵥ Y i = Y i := by
  intro i u
  let I : AddSubgroup (T i) := (AddAction.stabilizer H (Y i)).comap (T i).subtype
  have hI : I.index ≤ L.index :=
    orbit_stabilizer_index_bound L hL I (fun σ => hpres i σ)
  exact AddAction.mem_stabilizer_iff.mp (show L.index.factorial • (u : H) ∈
    AddAction.stabilizer H (Y i) from factorial_smul_mem I hI u)

/-- The set equality of (16), including the reverse inclusion via zero. -/
theorem levelwise_set_equality (Y : ℕ → Set H)
    (T : ℕ → AddSubgroup H) [∀ i, Finite (T i)]
    [∀ i, MulAction Γ (T i)] [∀ i, MulAction.IsPretransitive Γ (T i)]
    (L : Subgroup Γ) (hL : 0 < L.index)
    (hpres : ∀ i (σ : L), (↑(σ • (0 : T i)) : H) ∈ AddAction.stabilizer H (Y i)) :
    ∀ i, Y i + Set.range (fun u : T i => L.index.factorial • (u : H)) = Y i := by
  intro i
  ext x
  constructor
  · rintro ⟨y, hy, _, ⟨u, rfl⟩, rfl⟩
    have he := levelwise_stabilization Y T L hL hpres i u
    exact he.subset (Set.mem_vadd_set.mpr ⟨y, hy, add_comm _ _⟩)
  · intro hx
    exact ⟨x, hx, 0, ⟨0, by simp⟩, add_zero x⟩

/-- Identify each geometric fiber with its torsion group T i, based at
the signed sum of lifts. The action need only permute the geometric points.
The same finite-index subgroup L acts at all levels. -/
theorem uniform_tower_stabilizer (ev : ℕ → A →+ H) (Y : ℕ → Set H) (S : Set A)
    (hS : ∀ z, z ∈ S ↔ ∀ i, ev i z ∈ Y i) (p : ℕ)
    (hcompat : ∀ i z, p ^ i • ev i z = ev 0 z)
    (T : ℕ → AddSubgroup H) [∀ i, Finite (T i)]
    (hT : ∀ i x, p ^ i • x = 0 → x ∈ T i)
    [∀ i, MulAction Γ (T i)] [∀ i, MulAction.IsPretransitive Γ (T i)]
    (L : Subgroup Γ) (hL : 0 < L.index)
    (hpres : ∀ i (σ : L), (↑(σ • (0 : T i)) : H) ∈ AddAction.stabilizer H (Y i)) :
    ∀ u, ev 0 u = 0 → L.index.factorial • u ∈ AddAction.stabilizer A S := by
  intro u hu
  apply levelwise_stabilizer ev Y S hS
  intro i
  have hi : ev i u ∈ T i := hT i _ ((hcompat i u).trans hu)
  rw [map_nsmul]
  exact AddAction.mem_stabilizer_iff.mpr (levelwise_stabilization Y T L hL hpres i ⟨_, hi⟩)

/-- The uniform multiplier gives torsion differences for all the lifted
specializations when the stabilizer of their closure is finite. -/
theorem tower_torsion {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [ContinuousConstVAdd G G] (ev : ℕ → A →+ H) (Y : ℕ → Set H) (S : Set A)
    (hS : ∀ z, z ∈ S ↔ ∀ i, ev i z ∈ Y i) (p : ℕ)
    (hcompat : ∀ i z, p ^ i • ev i z = ev 0 z)
    (T : ℕ → AddSubgroup H) [∀ i, Finite (T i)]
    (hT : ∀ i x, p ^ i • x = 0 → x ∈ T i)
    [∀ i, MulAction Γ (T i)] [∀ i, MulAction.IsPretransitive Γ (T i)]
    (L : Subgroup Γ) (hL : 0 < L.index)
    (hpres : ∀ i (σ : L), (↑(σ • (0 : T i)) : H) ∈ AddAction.stabilizer H (Y i))
    (φ : A →+ G) (c : G)
    (hfin : Finite (AddAction.stabilizer G (closure ((fun z => c + φ z) '' S))))
    (htor : ∀ h : H, IsOfFinAddOrder h) (z z₀ : A) :
    IsOfFinAddOrder ((c + φ z) - (c + φ z₀)) := by
  exact specialized_difference_torsion S φ c (ev 0) (Nat.factorial_pos _)
    (uniform_tower_stabilizer ev Y S hS p hcompat T hT L hL hpres) hfin (htor _)

end TateVoloch
