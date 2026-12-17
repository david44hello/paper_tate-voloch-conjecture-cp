-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Tactic.Linarith

/-! Independent valuations modulo the rationals and polynomial evaluation. -/

public section

namespace TateVolochCp.Proofs

open MvPolynomial

/-- The rational-valued characters form a saturated subgroup. -/
theorem sec8_rational_saturated_sublattice {d : ℕ} (r : Fin d → ℝ) :
    ∃ Λ : AddSubgroup (Fin d → ℤ),
      (∀ m, m ∈ Λ ↔ ∃ t : ℚ, ∑ i, (m i : ℝ) * r i = t) ∧
        ∀ (k : ℤ) (m : Fin d → ℤ), k ≠ 0 → k • m ∈ Λ → m ∈ Λ := by
  let Λ : AddSubgroup (Fin d → ℤ) := {
    carrier := {m | ∃ t : ℚ, ∑ i, (m i : ℝ) * r i = t}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := by
      rintro x y ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
        Rat.cast_add, ha, hb]⟩
    neg_mem' := by
      rintro x ⟨a, ha⟩
      exact ⟨-a, by simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
        Rat.cast_neg, ha]⟩ }
  refine ⟨Λ, fun _ => Iff.rfl, ?_⟩
  rintro k m hk ⟨a, ha⟩
  refine ⟨a / (k : ℚ), ?_⟩
  simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at ha
  rw [Rat.cast_div, Rat.cast_intCast, eq_div_iff (Int.cast_ne_zero.mpr hk), mul_comm]
  exact ha


/-- Equal term valuations give an integral relation modulo the rationals. -/
theorem sec8_1_no_ties {h : ℕ} (r : Fin h → ℝ)
    (hind : ∀ m : Fin h → ℤ, (∃ t : ℚ, ∑ i, (m i : ℝ) * r i = t) → m = 0)
    (a b : ℚ) (m m' : Fin h → ℤ)
    (heq : (a : ℝ) + ∑ i, (m i : ℝ) * r i = b + ∑ i, (m' i : ℝ) * r i) : m = m' := by
  apply sub_eq_zero.mp
  apply hind
  refine ⟨b - a, ?_⟩
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, Rat.cast_sub]
  linarith

section
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))

private theorem value_prod {ι : Type*} (s : Finset ι) (f : ι → K) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, v.map_mul, ih]

variable (D : Subfield K) {h : ℕ} (u : Fin h → K) (r : Fin h → ℝ)

/-- The value of each term is its coefficient value plus the exponent pairing. -/
theorem value_monomial (hu : ∀ i, v (u i) = (r i : WithTop ℝ))
    (m : Fin h →₀ ℕ) (c : D) :
    v (aeval u (monomial m c)) = v (c : K) + ↑(∑ i, (m i : ℝ) * r i) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), v.map_mul,
      value_prod, WithTop.coe_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [v.map_pow, hu, ← WithTop.coe_nsmul, nsmul_eq_mul]

/-- The monomial with minimum value determines the value of every nonzero
polynomial. The same monomial works for every tuple with those values. -/
theorem dominant_monomial
    (hD : ∀ c ∈ D, c ≠ 0 → ∃ t : ℚ, v c = ((t : ℝ) : WithTop ℝ))
    (hu : ∀ i, v (u i) = (r i : WithTop ℝ))
    (hind : ∀ m : Fin h → ℤ, (∃ t : ℚ, ∑ i, (m i : ℝ) * r i = t) → m = 0)
    (P : MvPolynomial (Fin h) D) (hP : P ≠ 0) :
    v (aeval u P) ≠ ⊤ ∧
      ∀ w : Fin h → K, (∀ i, v (w i) = (r i : WithTop ℝ)) → v (aeval w P) = v (aeval u P) := by
  classical
  let term (w : Fin h → K) (m : Fin h →₀ ℕ) := aeval w (monomial m (P.coeff m))
  have hval (m) (hm : m ∈ P.support) : ∃ a : ℚ, v (term u m) =
      ((a : ℝ) + ∑ i, ((m i : ℤ) : ℝ) * r i : ℝ) := by
    have hn : (P.coeff m : K) ≠ 0 :=
      fun he => (mem_support_iff.mp hm) (Subtype.ext he)
    obtain ⟨a, ha⟩ := hD _ (P.coeff m).property hn
    refine ⟨a, ?_⟩
    unfold term
    rw [value_monomial v D u r hu, ha, WithTop.coe_add]
    simp
  have hinj : Set.InjOn (fun m => v (term u m)) (P.support : Set (Fin h →₀ ℕ)) := by
    intro m hm m' hm' he
    obtain ⟨a, ha⟩ := hval _ hm
    obtain ⟨b, hb⟩ := hval _ hm'
    change v (term u m) = v (term u m') at he
    rw [ha, hb, WithTop.coe_inj] at he
    have hc := sec8_1_no_ties r hind a b (fun i => m i) (fun i => m' i) he
    exact Finsupp.ext fun i => Int.ofNat_inj.mp (congrFun hc i)
  obtain ⟨j, hj, hmin⟩ := P.support.exists_min_image (fun m => v (term u m))
    (support_nonempty.mpr hP)
  have hlead (w : Fin h → K) (hw : ∀ i, v (w i) = (r i : WithTop ℝ)) :
      v (aeval w P) = v (term u j) := by
    have ht (m) : v (term w m) = v (term u m) := by
      unfold term
      rw [value_monomial v D w r hw, value_monomial v D u r hu]
    have hlt : ∀ m ∈ P.support \ {j}, v (term w j) < v (term w m) := by
      intro m hm
      obtain ⟨hms, hmj⟩ := Finset.mem_sdiff.mp hm
      rw [ht, ht]
      exact lt_of_le_of_ne (hmin m hms) fun he =>
        hmj (Finset.mem_singleton.mpr (hinj hms hj he.symm))
    conv_lhs => rw [P.as_sum, map_sum]
    exact (show v (∑ m ∈ P.support, term w m) = v (term w j) from
      (AddValuation.toValuation v).map_sum_eq_of_lt (f := term w) hj hlt).trans (ht j)
  rw [hlead u hu]
  obtain ⟨a, ha⟩ := hval j hj
  exact ⟨ha ▸ WithTop.coe_ne_top, hlead⟩

end

/-- Rational coefficient values and independent variable values modulo
the rationals force injectivity of polynomial evaluation. -/
theorem sec8_1_algebraic_independence {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (D : Subfield K) (hD : ∀ c ∈ D, c ≠ 0 → ∃ t : ℚ, v c = ((t : ℝ) : WithTop ℝ))
    {h : ℕ} (u : Fin h → K) (r : Fin h → ℝ) (hu : ∀ i, v (u i) = (r i : WithTop ℝ))
    (hind : ∀ m : Fin h → ℤ, (∃ t : ℚ, ∑ i, (m i : ℝ) * r i = t) → m = 0) :
    AlgebraicIndependent D u := by
  apply algebraicIndependent_iff.mpr
  intro P he
  by_contra hP
  exact (dominant_monomial v D u r hD hu hind P hP).1 (v.top_iff.mpr he)

end TateVolochCp.Proofs
