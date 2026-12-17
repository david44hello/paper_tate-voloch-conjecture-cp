-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.RingTheory.Valuation.Basic

/-! The extension to the completion used with the independent coordinates. -/

public section

namespace TateVolochCp.Proofs

open UniformSpace

/-- An automorphism preserving the additive valuation extends to an isometric
automorphism of the completion for the norm determined by the valuation. -/
theorem sec8_1_completion {K : Type*} [NormedField K]
    (v : AddValuation K (WithTop ℝ)) (hv : ∀ x y : K, v x = v y → ‖x‖ = ‖y‖)
    (e : K ≃+* K) (he : ∀ x : K, v (e x) = v x) :
    ∃ E : Completion K ≃+* Completion K, Isometry E ∧
      ∀ x : K, E (x : Completion K) = (e x : Completion K) := by
  have hi : Isometry e.toRingHom := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm_sub, dist_eq_norm_sub, ← map_sub]
    exact hv _ _ (he _)
  have hj : Isometry e.symm.toRingHom := by
    apply Isometry.of_dist_eq
    intro x y
    rw [← hi.dist_eq]
    change dist (e (e.symm x)) (e (e.symm y)) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  let f := Completion.mapRingHom e.toRingHom hi.continuous
  let g := Completion.mapRingHom e.symm.toRingHom hj.continuous
  have hf : Isometry f := Completion.isometry_mapRingHom hi
  have hg : Isometry g := Completion.isometry_mapRingHom hj
  have hcoe (x : K) : f (x : Completion K) = (e x : Completion K) :=
    Completion.mapRingHom_coe hi.continuous x
  have hcoe' (x : K) : g (x : Completion K) = (e.symm x : Completion K) :=
    Completion.mapRingHom_coe hj.continuous x
  have hsurj : Function.Surjective f := by
    intro x
    refine ⟨g x, ?_⟩
    refine Completion.induction_on (p := fun z => f (g z) = z) x
      (isClosed_eq (hf.continuous.comp hg.continuous) continuous_id) ?_
    intro a
    rw [hcoe', hcoe, e.apply_symm_apply]
  exact ⟨RingEquiv.ofBijective f ⟨hf.injective, hsurj⟩, hf, hcoe⟩

end TateVolochCp.Proofs
