-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TateVolochCp.Defs
public import TateVolochCp.Proofs.Scales
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Tactic.Linarith

/-!
# Sparse sequences

Proofs for §2.1 (the sparse sequences (3) form a rational vector space and tend to zero) and for
the two lattice steps of the proof of Proposition 4.2.
-/

@[expose] public section

open Filter Topology

namespace TateVolochCp.Proofs

open TateVolochCp

theorem isSparse_of_eventuallyEq {ι : Type*} {L : Filter ι} {p : ℕ} {x y : ι → ℚ}
    (hxy : x =ᶠ[L] y) (hy : IsSparse L p y) : IsSparse L p x := by
  obtain ⟨r, b, e, he, hye⟩ := hy
  exact ⟨r, b, e, he, hxy.trans hye⟩

theorem isSparse_zero {ι : Type*} (L : Filter ι) (p : ℕ) : IsSparse L p 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, Eventually.of_forall fun n => by simp⟩

theorem isSparse_add {ι : Type*} {L : Filter ι} {p : ℕ} {x y : ι → ℚ}
    (hx : IsSparse L p x) (hy : IsSparse L p y) : IsSparse L p (x + y) := by
  obtain ⟨r, b, e, he, hxe⟩ := hx
  obtain ⟨s, b', e', he', hye⟩ := hy
  refine ⟨r + s, Fin.append b b', Fin.append e e', ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using he i
    · simpa using he' i
  · filter_upwards [hxe, hye] with n hn hn'
    simp only [Pi.add_apply, hn, hn', Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem isSparse_smul {ι : Type*} {L : Filter ι} {p : ℕ} (c : ℚ) {x : ι → ℚ}
    (hx : IsSparse L p x) : IsSparse L p (c • x) := by
  obtain ⟨r, b, e, he, hxe⟩ := hx
  refine ⟨r, fun j => c * b j, e, he, ?_⟩
  filter_upwards [hxe] with n hn
  simp only [Pi.smul_apply, smul_eq_mul, hn, Finset.mul_sum, mul_assoc]

theorem sec2_1_sparse_vector_space {ι : Type*} (L : Filter ι) (p : ℕ) :
    IsSparse L p 0 ∧
      (∀ x y : ι → ℚ, IsSparse L p x → IsSparse L p y → IsSparse L p (x + y)) ∧
      ∀ (c : ℚ) (x : ι → ℚ), IsSparse L p x → IsSparse L p (c • x) :=
  ⟨isSparse_zero L p, fun _ _ hx hy => isSparse_add hx hy, fun c _ hx => isSparse_smul c hx⟩

theorem sec2_1_sparse_tendsto_zero {ι : Type*} (L : Filter ι) {p : ℕ} (hp : 2 ≤ p)
    {x : ι → ℚ} (hx : IsSparse L p x) : Tendsto (fun n => (x n : ℝ)) L (𝓝 0) := by
  obtain ⟨r, b, e, he, hxe⟩ := hx
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hterm : ∀ j, Tendsto (fun n => (b j : ℝ) * (p : ℝ) ^ e j n) L (𝓝 0) := by
    intro j
    simpa using (decay_zpow (he j) hp1).const_mul (b j : ℝ)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin r)) (fun j _ => hterm j)
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hxe] with n hn
  simp [hn]

/-- The pairing of a character `m` with `r_n`, as a sequence of rationals. -/
def pairing {ι : Type*} {d : ℕ} (r : ι → Fin d → ℚ) (m : Fin d → ℤ) : ι → ℚ :=
  fun n => ∑ i, (m i : ℚ) * r n i

theorem prop_4_2_saturated_sublattice {ι : Type*} (L : Filter ι) (p : ℕ) {d : ℕ}
    (r : ι → Fin d → ℚ) :
    ∃ Λ : AddSubgroup (Fin d → ℤ),
      (∀ m, m ∈ Λ ↔ IsSparse L p (fun n => ∑ i, (m i : ℚ) * r n i)) ∧
        ∀ (k : ℤ) (m : Fin d → ℤ), k ≠ 0 → k • m ∈ Λ → m ∈ Λ := by
  refine ⟨{ carrier := {m | IsSparse L p (pairing r m)}
            add_mem' := fun {m m'} hm hm' => ?_
            zero_mem' := ?_
            neg_mem' := fun {m} hm => ?_ }, fun m => Iff.rfl, ?_⟩
  · show IsSparse L p (pairing r (m + m'))
    refine isSparse_of_eventuallyEq (Eventually.of_forall fun n => ?_) (isSparse_add hm hm')
    simp [pairing, add_mul, Finset.sum_add_distrib]
  · show IsSparse L p (pairing r 0)
    refine isSparse_of_eventuallyEq (Eventually.of_forall fun n => ?_) (isSparse_zero L p)
    simp [pairing]
  · show IsSparse L p (pairing r (-m))
    refine isSparse_of_eventuallyEq (Eventually.of_forall fun n => ?_) (isSparse_smul (-1) hm)
    simp [pairing, Finset.sum_neg_distrib]
  · intro k m hk hkm
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    show IsSparse L p (pairing r m)
    refine isSparse_of_eventuallyEq (Eventually.of_forall fun n => ?_)
      (isSparse_smul (1 / (k : ℚ)) (show IsSparse L p (pairing r (k • m)) from hkm))
    simp only [pairing, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_div_mul_eq_div, eq_div_iff hk']
    ring

theorem prop_4_2_no_ties {ι : Type*} (U : Ultrafilter ι) (p : ℕ) {d : ℕ} (r : ι → Fin d → ℚ)
    (hcompl : ∀ m : Fin d → ℤ, IsSparse (U : Filter ι) p (fun n => ∑ i, (m i : ℚ) * r n i) →
      m = 0)
    (a a' : ι → ℚ) (ha : IsSparse (U : Filter ι) p a) (ha' : IsSparse (U : Filter ι) p a')
    (m m' : Fin d → ℤ) (hne : m ≠ m') :
    ∀ᶠ n in (U : Filter ι),
      a n + ∑ i, (m i : ℚ) * r n i ≠ a' n + ∑ i, (m' i : ℚ) * r n i := by
  refine Ultrafilter.eventually_not.mpr fun heq => hne ?_
  have hs : IsSparse (U : Filter ι) p (fun n => ∑ i, ((m - m') i : ℚ) * r n i) := by
    refine isSparse_of_eventuallyEq ?_ (isSparse_add ha' (isSparse_smul (-1) ha))
    filter_upwards [heq] with n hn
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  exact sub_eq_zero.mp (hcompl _ hs)

end TateVolochCp.Proofs
