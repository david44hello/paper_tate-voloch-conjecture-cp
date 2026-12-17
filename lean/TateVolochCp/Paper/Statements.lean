-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TateVolochCp.Defs
public import TateVolochCp.Proofs.Separation
public import TateVolochCp.Proofs.Sparse
public import TateVolochCp.Proofs.Primitive
public import TateVolochCp.Proofs.Scales
public import TateVolochCp.Proofs.Small
public import TateVolochCp.Proofs.Towers
public import TateVolochCp.Proofs.Locus
public import TateVolochCp.Proofs.Periods
public import TateVolochCp.Proofs.Independence
public import TateVolochCp.Proofs.Field
public import TateVolochCp.Proofs.Completion
public import TateVolochCp.Proofs.Valuations
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousOn
public import Mathlib.NumberTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# Statements

One theorem per formalized claim of the paper *The Tate–Voloch conjecture over `ℂ_p`*.
Each docstring names the section of the paper. Theorems A and B, and the geometric content of
§§5–8 (semiabelian varieties over `ℂ_p`, their Berkovich analytifications, Raynaud
uniformization, tilted multiplication towers and the Manin–Mumford theorem of Pink–Rössler), are
beyond Lean's library; `CLAIM_MAP.tsv` records what is outside the formalization. The steps of
their proofs stated here are the paper's own arguments, in the generality in which the paper uses
them; geometric facts that such a step only uses are explicit hypotheses of its statement.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace TateVolochCp

/-! ## §1.1 Reductions -/

/-- §1.1, the deduction of (1) from Theorem B. `A` is the space (the Berkovich analytification
`G^an`), `T` the torsion points, `X` the points of `X^an`, `d` the distance to `X` (continuous on
the compact closure of `T`, vanishing on that closure only on `X`). For each point `x` of the
closure some continuous projection `π q` (the quotient by the subgroup underlying the torsion
coset that is the locus `loc x` of `x`, Theorem B) sends `x` to the image of a torsion point, and
torsion points with that image lie in `loc x`; projected torsion is discrete at its own points
(the classical torsion points are closed and discrete in the classical points); and the locus of a
point of `X` lies in `X`. Then the torsion points outside `X` have distance at least some
`c > 0`. -/
theorem sec1_1_theorem_A_from_B {A Q : Type*} [TopologicalSpace A]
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
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ T \ X, c ≤ d y :=
  TateVoloch.separation_of_coset_loci T X loc π hcompact hπ hcoset hdisc hloc d hd hzero

/-! ## §2.1 Sparse sequences and the group `V_M` -/

/-- §2.1, after (3): the sparse sequences form a rational vector space (with equality along the
filter); here: zero is sparse and sparse sequences are closed under sums and rational multiples. -/
theorem sec2_1_sparse_vector_space {ι : Type*} (L : Filter ι) (p : ℕ) :
    IsSparse L p 0 ∧
      (∀ x y : ι → ℚ, IsSparse L p x → IsSparse L p y → IsSparse L p (x + y)) ∧
      ∀ (c : ℚ) (x : ι → ℚ), IsSparse L p x → IsSparse L p (c • x) :=
  TateVolochCp.Proofs.sec2_1_sparse_vector_space L p

/-- §2.1, after (3): every sparse sequence tends to zero (here for `p ≥ 2`). -/
theorem sec2_1_sparse_tendsto_zero {ι : Type*} (L : Filter ι) {p : ℕ} (hp : 2 ≤ p)
    {x : ι → ℚ} (hx : IsSparse L p x) : Tendsto (fun n => (x n : ℝ)) L (𝓝 0) :=
  TateVolochCp.Proofs.sec2_1_sparse_tendsto_zero L hp hx

/-- §2.1, after (2): every nonzero `x ∈ V_M` has a unique expression `x = F^h w` with `h ∈ ℤ` and
`w ∈ M \ F M`. The depth `ℓ` of §2 enters through the facts that the paper derives from power
series and that this step uses: `ℓ z = ∞` exactly for `z = 0`, `ℓ (F z) = q ℓ(z)` with `q > 1`,
and `ℓ` is bounded below on `M` by a positive constant (so `F^j M` tends uniformly to zero). -/
theorem sec2_1_primitive_expression {U : Type*} [AddCommGroup U] (F : U ≃+ U)
    (M : AddSubgroup U) (hFM : ∀ z ∈ M, F z ∈ M)
    (ℓ : U → ENNReal) (hℓ0 : ∀ z, ℓ z = ⊤ ↔ z = 0)
    (q : ENNReal) (hq1 : 1 < q) (hqtop : q ≠ ⊤) (hℓF : ∀ z, ℓ (F z) = q * ℓ z)
    (c : ENNReal) (hc : 0 < c) (hcM : ∀ z ∈ M, c ≤ ℓ z) :
    ∀ x ∈ divisionHull F M, x ≠ 0 →
      ∃! hw : ℤ × U, hw.2 ∈ M ∧ (∀ z ∈ M, F z ≠ hw.2) ∧ x = (F.toEquiv ^ hw.1) hw.2 :=
  TateVolochCp.Proofs.sec2_1_primitive_expression F M hFM ℓ hℓ0 q hq1 hqtop hℓF c hc hcM

/-! ## §3 The separation theorem: scales -/

/-- §3.1, proof of Lemma 3.1: with separated scales `s_{j,n} = q^{h_{j,n}}`
(`h_{j+1,n} - h_{j,n} → +∞`), a valuation `∑_j d_j s_{j,n}` with a nonzero coefficient vector `d`
has magnitude at least a positive constant times the first scale `s_{1,n}`. In particular two
product basis elements with distinct valuation vectors have distinct valuations, separated by at
least a positive constant times `s_{1,n}` (apply this to the difference of the vectors). -/
theorem lemma_3_1_distinct_valuations {ι : Type*} (L : Filter ι) {r : ℕ}
    (h : Fin (r + 1) → ι → ℤ)
    (hgap : ∀ j : Fin r, Tendsto (fun n => h j.succ n - h j.castSucc n) L atTop)
    {q : ℝ} (hq : 1 < q) (d : Fin (r + 1) → ℝ) (hd : d ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in L, c * q ^ h 0 n ≤ |∑ j, d j * q ^ h j n| :=
  TateVolochCp.Proofs.lemma_3_1_distinct_valuations L h hgap hq d hd

/-- §3.1, Lemma 3.1: the valuation (5) is `O(s_{r,n})`, the last scale. -/
theorem lemma_3_1_big_O {ι : Type*} (L : Filter ι) {r : ℕ} (h : Fin (r + 1) → ι → ℤ)
    (hgap : ∀ j : Fin r, Tendsto (fun n => h j.succ n - h j.castSucc n) L atTop)
    {q : ℝ} (hq : 1 < q) (d : Fin (r + 1) → ℝ) :
    ∃ C : ℝ, ∀ᶠ n in L, |∑ j, d j * q ^ h j n| ≤ C * q ^ h (Fin.last r) n :=
  TateVolochCp.Proofs.lemma_3_1_big_O L h hgap hq d

/-- §3.2: along an ultrafilter an integer sequence is either a fixed integer, or tends to `+∞`,
or tends to `-∞`. In particular two integer exponents whose difference stays bounded differ by a
fixed integer, and the distinct classes left after merging exponents with bounded differences can be
put in increasing order with gaps tending to infinity. -/
theorem sec3_2_exponent_trichotomy {ι : Type*} (U : Ultrafilter ι) (a : ι → ℤ) :
    (∃ k : ℤ, ∀ᶠ n in (U : Filter ι), a n = k) ∨ Tendsto a (U : Filter ι) atTop ∨
      Tendsto a (U : Filter ι) atBot :=
  TateVolochCp.Proofs.sec3_2_exponent_trichotomy U a

/-! ## §4 Adjoining torus coordinates -/

/-- §4.1, proof of Proposition 4.2: the characters `m ∈ ℤ^d` for which `⟨m, r_n⟩` is sparse form a
saturated sublattice (by (3)). -/
theorem prop_4_2_saturated_sublattice {ι : Type*} (L : Filter ι) (p : ℕ) {d : ℕ}
    (r : ι → Fin d → ℚ) :
    ∃ Λ : AddSubgroup (Fin d → ℤ),
      (∀ m, m ∈ Λ ↔ IsSparse L p (fun n => ∑ i, (m i : ℚ) * r n i)) ∧
        ∀ (k : ℤ) (m : Fin d → ℤ), k ≠ 0 → k • m ∈ Λ → m ∈ Λ :=
  TateVolochCp.Proofs.prop_4_2_saturated_sublattice L p r

/-- §4.1, proof of Proposition 4.2: in the remaining power coordinates (no nonzero character has a
sparse pairing), two distinct terms whose coefficients have sparse valuations cannot have equal
valuation along the ultrafilter. -/
theorem prop_4_2_no_ties {ι : Type*} (U : Ultrafilter ι) (p : ℕ) {d : ℕ} (r : ι → Fin d → ℚ)
    (hcompl : ∀ m : Fin d → ℤ, IsSparse (U : Filter ι) p (fun n => ∑ i, (m i : ℚ) * r n i) →
      m = 0)
    (a a' : ι → ℚ) (ha : IsSparse (U : Filter ι) p a) (ha' : IsSparse (U : Filter ι) p a')
    (m m' : Fin d → ℤ) (hne : m ≠ m') :
    ∀ᶠ n in (U : Filter ι),
      a n + ∑ i, (m i : ℚ) * r n i ≠ a' n + ∑ i, (m' i : ℚ) * r n i :=
  TateVolochCp.Proofs.prop_4_2_no_ties U p r hcompl a a' ha ha' m m' hne

/-! ## §5 The multiplication tower -/

/-- §5, after (12): if points agreeing to depth `s > 0` have multiples by `p` agreeing to depth at
least `min(s + 1, 2s)`, then the depths `d_m` reached after `m` steps from `d_0 = η > 0` tend to
infinity. -/
theorem sec5_depth_tendsto {d : ℕ → ℝ} (hd0 : 0 < d 0)
    (hstep : ∀ m, min (d m + 1) (2 * d m) ≤ d (m + 1)) : Tendsto d atTop atTop :=
  TateVolochCp.Proofs.sec5_depth_tendsto hd0 hstep

/-! ## §6 Specialization over a trivially valued field -/

/-- §6.1: changing the `i`th input of the `a`th ghost polynomial by a multiple of `p` changes its
term `p^i X_i^{p^{a-i}}` by a multiple of `p^{a+1}`. -/
theorem sec6_1_ghost_term {R : Type*} [CommRing R] (p : ℕ) {a i : ℕ} (hi : i ≤ a) {x y : R}
    (hxy : (p : R) ∣ x - y) :
    (p : R) ^ (a + 1) ∣ (p : R) ^ i * x ^ p ^ (a - i) - (p : R) ^ i * y ^ p ^ (a - i) :=
  TateVolochCp.Proofs.sec6_1_ghost_term p hi hxy

/-- §6.3, Lemma 6.2, (16) at every level. `T i` is the finite group `H[p^i](k)` inside `H`, and
`Y i` is `W_i`. Each geometric fiber is identified with `T i` based at the signed sum of lifts, on
which a group `Γ` (the absolute Galois group of `k(H)(t)`) acts transitively; `L` is the
finite-index subgroup fixing `M`, whose translates of the base point preserve `W_i`. Then
`N = [Γ : L]!` satisfies `W_i + [N] H[p^i](k) = W_i` for every `i`. -/
theorem lemma_6_2_levelwise {H Γ : Type*} [AddCommGroup H] [Group Γ] (Y : ℕ → Set H)
    (T : ℕ → AddSubgroup H) [∀ i, Finite (T i)]
    [∀ i, MulAction Γ (T i)] [∀ i, MulAction.IsPretransitive Γ (T i)]
    (L : Subgroup Γ) (hL : 0 < L.index)
    (hpres : ∀ i (σ : L), (↑(σ • (0 : T i)) : H) ∈ AddAction.stabilizer H (Y i)) :
    ∀ i, Y i + Set.range (fun u : T i => L.index.factorial • (u : H)) = Y i :=
  TateVoloch.levelwise_set_equality Y T L hL hpres

/-- §6.3–6.4, the consequence of Lemma 6.2 for towers used in Proposition 6.3. `A` is the group of
towers, `ev i` its level `i`, `S` the towers whose level `i` lies in `W_i = Y i` for every `i`,
`T i` the points `H[p^i](k)` (finite, containing every `x` with `p^i x = 0`), with `Γ`, `L` as in
`lemma_6_2_levelwise`. Then every tower `u` with level zero `0` (a tower in `T_p H`) has
`[Γ : L]! u` stabilizing `S`, that is `S + [N] u = S`. -/
theorem lemma_6_2_uniform_stabilizer {A H Γ : Type*} [AddCommGroup A] [AddCommGroup H] [Group Γ]
    (ev : ℕ → A →+ H) (Y : ℕ → Set H) (S : Set A)
    (hS : ∀ z, z ∈ S ↔ ∀ i, ev i z ∈ Y i) (p : ℕ)
    (hcompat : ∀ i z, p ^ i • ev i z = ev 0 z)
    (T : ℕ → AddSubgroup H) [∀ i, Finite (T i)]
    (hT : ∀ i x, p ^ i • x = 0 → x ∈ T i)
    [∀ i, MulAction Γ (T i)] [∀ i, MulAction.IsPretransitive Γ (T i)]
    (L : Subgroup Γ) (hL : 0 < L.index)
    (hpres : ∀ i (σ : L), (↑(σ • (0 : T i)) : H) ∈ AddAction.stabilizer H (Y i)) :
    ∀ u, ev 0 u = 0 → L.index.factorial • u ∈ AddAction.stabilizer A S :=
  TateVoloch.uniform_tower_stabilizer ev Y S hS p hcompat T hT L hL hpres

/-- §6.4, proof of Proposition 6.3: a translation preserving the set of towers preserves the
closure of the corresponding specializations `c + φ(z)`. -/
theorem prop_6_3_specializations_stable {A G : Type*} [AddCommGroup A] [AddCommGroup G]
    [TopologicalSpace G] [ContinuousConstVAdd G G] (S : Set A) (φ : A →+ G) (c : G) {u : A}
    (hu : u ∈ AddAction.stabilizer A S) :
    φ u ∈ AddAction.stabilizer G (closure ((fun z => c + φ z) '' S)) :=
  TateVoloch.specializations_stable S φ c hu

/-- §6.4, proof of Proposition 6.3: under the hypotheses of Lemma 6.2, when every point of `H` has
finite order (`k` is algebraic over a finite field) and the closure `Z` of the specializations
`c + φ(z)` has finite stabilizer, any two specializations differ by a torsion point. -/
theorem prop_6_3_torsion_differences {A H Γ G : Type*} [AddCommGroup A] [AddCommGroup H]
    [Group Γ] [AddCommGroup G] [TopologicalSpace G] [ContinuousConstVAdd G G]
    (ev : ℕ → A →+ H) (Y : ℕ → Set H) (S : Set A)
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
    IsOfFinAddOrder ((c + φ z) - (c + φ z₀)) :=
  TateVoloch.tower_torsion ev Y S hS p hcompat T hT L hL hpres φ c hfin htor z z₀

/-- §6.4, end of the proof of Proposition 6.3. `G` carries a T1 topology with continuous
translations (the Zariski topology on the classical points), `S` is the set of specializations,
dense in its closure `Z` (the locus), which is irreducible with finite stabilizer, and the points
of `S` differ from `x₀ ∈ S` by torsion. Pink–Rössler [PR, Theorem 3.6(a)] enters as the explicit
hypothesis `hMM`, in the weaker form that a closed irreducible set with dense torsion lies in a
translate of its stabilizer. Then `Z` is the single point `x₀`. -/
theorem prop_6_3_point {G : Type*} [AddCommGroup G] [TopologicalSpace G] [T1Space G]
    [ContinuousConstVAdd G G] (S : Set G) (x₀ : G) (hx₀ : x₀ ∈ S)
    (htor : ∀ x ∈ S, IsOfFinAddOrder (x - x₀))
    (hirr : IsIrreducible (closure S))
    (hfin : Finite (AddAction.stabilizer G (closure S)))
    (hMM : ∀ V : Set G, IsClosed V → IsIrreducible V →
      V ⊆ closure {x | x ∈ V ∧ IsOfFinAddOrder x} →
      ∃ c, ∀ x ∈ V, x - c ∈ AddAction.stabilizer G V) :
    closure S = {x₀} :=
  TateVoloch.point_of_torsion_differences S x₀ hx₀ htor hirr hfin hMM

/-! ## §7 Uniformization and periods -/

/-- §7.1, (19): a lift `Q` of a torsion point with `[n]Q = ∑ a_j δ_j` can be changed by integral
combinations of the periods (which `ρ` kills) to `Q'` with the same image and `[n]Q' = ∑ b_j δ_j`,
`0 ≤ b_j < n`. -/
theorem sec7_1_reduce_periods {E G ι : Type*} [AddCommGroup E] [AddCommGroup G] [Fintype ι]
    (ρ : E →+ G) (δ : ι → E) (hδ : ∀ j, ρ (δ j) = 0)
    (Q : E) (n : ℤ) (hn : 0 < n) (a : ι → ℤ) (hQ : n • Q = ∑ j, a j • δ j) :
    ∃ Q' : E, ∃ b : ι → ℤ, ρ Q' = ρ Q ∧ (∀ j, 0 ≤ b j ∧ b j < n) ∧
      n • Q' = ∑ j, b j • δ j :=
  TateVoloch.reduce_periods ρ δ hδ Q n hn a hQ

/-- §7.1, after (19): each coordinate `t` of `trop(Q)` lies in a fixed bounded box, depending only
on the periods: `|t(Q)| ≤ ∑_j |t(δ_j)|`. -/
theorem sec7_1_period_box {E ι : Type*} [AddCommGroup E] [Fintype ι] (t : E →+ ℝ) (δ : ι → E)
    (Q : E) (n : ℤ) (hn : 0 < n) (a : ι → ℤ)
    (ha : ∀ j, 0 ≤ a j ∧ a j < n) (hQ : n • Q = ∑ j, a j • δ j) :
    |t Q| ≤ ∑ j, |t (δ j)| :=
  TateVoloch.period_box t δ Q n hn a ha hQ

/-- §7.1, (20): with a section `s` of tropicalization (`s(r) = p^r`), `e_P = Q - p^{trop Q}` and
the terms `δ_j - p^{trop δ_j}` have tropicalization zero, and `[n] e_P = ∑_j a_j (δ_j -
p^{trop δ_j})`. -/
theorem sec7_1_period_kernel {E R ι : Type*} [AddCommGroup E] [AddCommGroup R] [Fintype ι]
    (t : E →+ R) (s : R →+ E) (hs : ∀ x, t (s x) = x) (δ : ι → E)
    (Q : E) (n : ℤ) (a : ι → ℤ) (hQ : n • Q = ∑ j, a j • δ j) :
    t (Q - s (t Q)) = 0 ∧ (∀ j, t (δ j - s (t (δ j))) = 0) ∧
      n • (Q - s (t Q)) = ∑ j, a j • (δ j - s (t (δ j))) :=
  TateVoloch.period_kernel t s hs δ Q n a hQ

/-! ## §8 End of the proof -/

/-- §8: the characters `m ∈ ℤ^d` with `⟨m, r_∞⟩ ∈ ℚ` form a saturated sublattice. -/
theorem sec8_rational_saturated_sublattice {d : ℕ} (r : Fin d → ℝ) :
    ∃ Λ : AddSubgroup (Fin d → ℤ),
      (∀ m, m ∈ Λ ↔ ∃ t : ℚ, ∑ i, (m i : ℝ) * r i = t) ∧
        ∀ (k : ℤ) (m : Fin d → ℤ), k ≠ 0 → k • m ∈ Λ → m ∈ Λ :=
  TateVolochCp.Proofs.sec8_rational_saturated_sublattice r

/-- §8.1: over a subfield `D` whose nonzero elements have rational valuations (the field `D_L` of
§6.1, of value group `ℚ`), elements `u_i` whose valuations are linearly independent modulo `ℚ` (no
nonzero integral combination lies in `ℚ`) are algebraically independent: every nonzero polynomial
in them has a unique term of least valuation, since a tie would give an integral relation on the
valuations modulo `ℚ`. -/
theorem sec8_1_algebraic_independence {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (D : Subfield K) (hD : ∀ c ∈ D, c ≠ 0 → ∃ t : ℚ, v c = ((t : ℝ) : WithTop ℝ))
    {h : ℕ} (u : Fin h → K) (r : Fin h → ℝ) (hu : ∀ i, v (u i) = (r i : WithTop ℝ))
    (hind : ∀ m : Fin h → ℤ, (∃ t : ℚ, ∑ i, (m i : ℝ) * r i = t) → m = 0) :
    AlgebraicIndependent D u :=
  TateVolochCp.Proofs.sec8_1_algebraic_independence v D hD u r hu hind

/-- §8.1: under the hypotheses of `sec8_1_algebraic_independence`, replacing each `u_i` by
`α_i u_i`, with `α_i ∈ D` of valuation zero (the units of `𝒪_C` lie in `D_L`), defines an
automorphism of the field `D_L(u_1, …, u_h)` (here `IntermediateField.adjoin D (Set.range u)`)
that fixes `D_L` and preserves the valuation of every element: an isometry fixing `D_L`. Its
extension to the completion is `sec8_1_completion_extension`; the resulting equality of Berkovich
points is not formalized. -/
theorem sec8_1_field_automorphism {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (D : Subfield K) (hD : ∀ c ∈ D, c ≠ 0 → ∃ t : ℚ, v c = ((t : ℝ) : WithTop ℝ))
    {h : ℕ} (u : Fin h → K) (r : Fin h → ℝ) (hu : ∀ i, v (u i) = (r i : WithTop ℝ))
    (hind : ∀ m : Fin h → ℤ, (∃ t : ℚ, ∑ i, (m i : ℝ) * r i = t) → m = 0)
    (α : Fin h → D) (hα : ∀ i, v (α i : K) = 0) :
    ∃ e : ↥(IntermediateField.adjoin D (Set.range u)) ≃ₐ[D]
        ↥(IntermediateField.adjoin D (Set.range u)),
      (∀ i, (e ⟨u i, IntermediateField.subset_adjoin D _ (Set.mem_range_self i)⟩ : K) =
        (α i : K) * u i) ∧ ∀ x, v (e x : K) = v (x : K) :=
  TateVolochCp.Proofs.sec8_1_field_automorphism v D hD u r hu hind α hα

/-- §8.1: "It extends to its completion." For a normed field whose norm is determined by the
valuation (`|a| = p^{-v(a)}`), a ring automorphism preserving the valuation extends to an isometric
ring automorphism of the completion that agrees with it on the field. Stated for any such field;
its application to `D_L(u_1, …, u_h)` with the automorphism of `sec8_1_field_automorphism` is the
paper's, not a Lean link. -/
theorem sec8_1_completion_extension {K : Type*} [NormedField K]
    (v : AddValuation K (WithTop ℝ)) (hv : ∀ x y : K, v x = v y → ‖x‖ = ‖y‖)
    (e : K ≃+* K) (he : ∀ x : K, v (e x) = v x) :
    ∃ E : UniformSpace.Completion K ≃+* UniformSpace.Completion K, Isometry E ∧
      ∀ x : K, E (x : UniformSpace.Completion K) = (e x : UniformSpace.Completion K) :=
  TateVolochCp.Proofs.sec8_1_completion v hv e he

/-- §8.1, the valuation step behind the isometry: in a nonempty finite sum of nonzero terms with
pairwise distinct values, replacing each term by an element of the same value (for a Laurent monomial in
the `u_i`, replacing `u_i` by `α_i u_i` with `α_i` a unit) leaves the sum nonzero and does not
change its value. This is the step for one sum; the automorphism of the field `D_L(u_1, …, u_h)` is
`sec8_1_field_automorphism` and its extension to the completion `sec8_1_completion_extension`;
the resulting equality of Berkovich points is not formalized.
Mathlib's valuations are multiplicative, so "least valuation" is "largest value". -/
theorem sec8_1_unit_replacement_value {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (s : Finset ι) (f g : ι → K)
    (hs : s.Nonempty) (hne : ∀ i ∈ s, f i ≠ 0)
    (hinj : Set.InjOn (fun i => v (f i)) (s : Set ι))
    (hsame : ∀ i ∈ s, v (g i) = v (f i)) :
    (∑ i ∈ s, f i) ≠ 0 ∧ v (∑ i ∈ s, g i) = v (∑ i ∈ s, f i) :=
  TateVoloch.laurent_unit_isometry v s f g hs hne hinj hsame

end TateVolochCp
