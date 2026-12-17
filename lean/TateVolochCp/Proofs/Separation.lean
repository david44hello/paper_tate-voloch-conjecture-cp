-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Compactness and torsion cosets in the reduction from Theorem B to Theorem A. -/

public section

namespace TateVoloch
open Set Filter Topology

/-- For every limiting point, its locus on classical points is the fiber
of a continuous projection to a torsion point isolated among projected torsion.
Only the behavior of the fibers on torsion is needed. -/
theorem separation_of_coset_loci {A Q : Type*} [TopologicalSpace A]
    {Y : Q → Type*} [∀ q, TopologicalSpace (Y q)]
    (T X : Set A) (loc : A → Set A) (π : ∀ q, A → Y q)
    (hcompact : IsCompact (closure T))
    (hπ : ∀ q, Continuous (π q))
    (hcoset : ∀ x ∈ closure T, ∃ q, π q x ∈ π q '' T ∧
      ∀ y ∈ T, π q y = π q x → y ∈ loc x)
    (hdisc : ∀ q, ∀ z ∈ π q '' T, ∃ U ∈ 𝓝 z, ∀ t ∈ π q '' T, t ∈ U → t = z)
    (hloc : ∀ x ∈ X, loc x ⊆ X)
    (d : A → ℝ) (hd : ContinuousOn d (closure T))
    (hzero : ∀ x ∈ closure T, d x ≤ 0 → x ∈ X) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ T \ X, c ≤ d y := by
  have hsub : closure (T \ X) ⊆ closure T := closure_mono sdiff_subset
  have hpos : ∀ x ∈ closure (T \ X), 0 < d x := by
    intro x hx
    by_contra! hnonpos
    obtain ⟨q, hxt, hfiber⟩ := hcoset x (hsub hx)
    obtain ⟨U, hU, hi⟩ := hdisc q (π q x) hxt
    obtain ⟨y, hyU, hyT, hyX⟩ := mem_closure_iff_nhds.mp hx (π q ⁻¹' U)
      ((hπ q).continuousAt.preimage_mem_nhds hU)
    exact hyX (hloc x (hzero x (hsub hx) hnonpos)
      (hfiber y hyT (hi _ (mem_image_of_mem _ hyT) hyU)))
  obtain ⟨c, hc, hl⟩ := (hcompact.of_isClosed_subset isClosed_closure hsub).exists_forall_le'
    (hd.mono hsub) hpos
  exact ⟨c, hc, fun y hy => hl y (subset_closure hy)⟩

end TateVoloch
