-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Separation.Connected

/-! The last step of Proposition 6.3 for the Zariski topology on classical points. -/

public section
namespace TateVoloch
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [T1Space G]
    [ContinuousConstVAdd G G]

/-- Translate a dense set by one point to obtain dense torsion. Apply the
indicated consequence of Pink and Rössler, Theorem 3.6(a), supplied as
`hMM`. A translate of a subgroup of the finite stabilizer is finite,
and a finite irreducible closed set of classical points is a singleton. -/
theorem point_of_torsion_differences (S : Set G) (x₀ : G) (hx₀ : x₀ ∈ S)
    (htor : ∀ x ∈ S, IsOfFinAddOrder (x - x₀))
    (hirr : IsIrreducible (closure S))
    (hfin : Finite (AddAction.stabilizer G (closure S)))
    (hMM : ∀ V : Set G, IsClosed V → IsIrreducible V →
      V ⊆ closure {x | x ∈ V ∧ IsOfFinAddOrder x} →
      ∃ c, ∀ x ∈ V, x - c ∈ AddAction.stabilizer G V) :
    closure S = {x₀} := by
  let V := -x₀ +ᵥ closure S
  have hVirr : IsIrreducible V := by
    rw [show V = (fun x => -x₀ +ᵥ x) '' closure S from Set.image_vadd.symm]
    exact hirr.image _ (continuous_const_vadd _).continuousOn
  have hdense : V ⊆ closure {x | x ∈ V ∧ IsOfFinAddOrder x} := by
    change -x₀ +ᵥ closure S ⊆ _
    rw [← closure_vadd]
    apply closure_mono
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hx
    refine ⟨Set.mem_vadd_set.mpr ⟨y, subset_closure hy, rfl⟩, ?_⟩
    rw [vadd_eq_add, neg_add_eq_sub]
    exact htor y hy
  obtain ⟨c, hc⟩ := hMM V (isClosed_closure.vadd _) hVirr hdense
  have hsub : AddAction.stabilizer G V ≤ AddAction.stabilizer G (closure S) := by
    intro g hg
    have he := AddAction.mem_stabilizer_iff.mp hg
    rw [AddAction.mem_stabilizer_iff]
    calc
      g +ᵥ closure S = g +ᵥ (x₀ +ᵥ V) := by rw [show x₀ +ᵥ V = closure S from vadd_neg_vadd _ _]
      _ = x₀ +ᵥ (g +ᵥ V) := by rw [vadd_vadd, add_comm, add_vadd]
      _ = closure S := by rw [he]; exact vadd_neg_vadd _ _
  have hf : V.Finite := by
    have hf' : Set.Finite (AddAction.stabilizer G (closure S) : Set G) := Set.finite_coe_iff.mp hfin
    refine (hf'.image (fun g => g + c)).subset ?_
    exact fun x hx => ⟨x - c, hsub (hc x hx), sub_add_cancel _ _⟩
  have hV : V.Subsingleton := Set.not_nontrivial_iff.mp
    (fun hn => hVirr.isConnected.isPreconnected.infinite_of_nontrivial hn hf)
  have hsingle : (closure S).Subsingleton := by
    intro x hx y hy
    have he : -x₀ + x = -x₀ + y := hV (Set.mem_vadd_set.mpr ⟨x, hx, rfl⟩)
      (Set.mem_vadd_set.mpr ⟨y, hy, rfl⟩)
    exact add_left_cancel he
  exact hsingle.eq_singleton_of_mem (subset_closure hx₀)

end TateVoloch
