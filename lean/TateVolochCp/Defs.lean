-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Definitions

Shared definitions for the Lean statements of the paper
*The Tate–Voloch conjecture over `ℂ_p`*.

* `IsSparse L p x` is the paper's notion (3) of a sparse sequence of rational numbers: along the
  filter `L`, `x` agrees with a finite sum `∑_j b_j p^{e_{j,n}}` with `b_j ∈ ℚ`, integer exponents
  `e_{j,n}`, and `e_{j,n} → -∞` along `L`. The empty sum is allowed, so the zero sequence is sparse.
* `divisionHull F M` is the paper's group (2), `V_M = ⋃_{j ≥ 0} F^{-j} M`, for an additive
  automorphism `F : U ≃+ U` of a commutative group `U` and a subgroup `M` of `U`; integer powers
  `F^h` are taken in the permutation group `Equiv.Perm U`.
-/

@[expose] public section

open Filter

namespace TateVolochCp

/-- The paper's (3): `x` is sparse along `L` if, along `L`, it equals a finite sum
`∑_{j=1}^r b_j p^{e_{j,n}}` with `b_j ∈ ℚ`, `e_{j,n} ∈ ℤ` and `e_{j,n} → -∞` along `L`. -/
def IsSparse {ι : Type*} (L : Filter ι) (p : ℕ) (x : ι → ℚ) : Prop :=
  ∃ (r : ℕ) (b : Fin r → ℚ) (e : Fin r → ι → ℤ),
    (∀ j, Tendsto (e j) L atBot) ∧ x =ᶠ[L] fun n => ∑ j, b j * (p : ℚ) ^ e j n

/-- The paper's (2): `V_M = ⋃_{j ≥ 0} F^{-j} M`, the points `x` with `F^j x ∈ M` for some
`j ≥ 0`. Powers of `F` are taken in the permutation group of `U`. -/
def divisionHull {U : Type*} [AddCommGroup U] (F : U ≃+ U) (M : AddSubgroup U) : Set U :=
  {x | ∃ j : ℕ, (F.toEquiv ^ j) x ∈ M}

end TateVolochCp
