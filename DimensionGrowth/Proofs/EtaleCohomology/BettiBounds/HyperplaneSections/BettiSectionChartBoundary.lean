/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionChartDimension
import Mathlib.RingTheory.Algebraic.MvPolynomial

/-! Every nonempty principal phase chart in positive base dimension has
a boundary in any proper compactification. One original coordinate
stays transcendental after localization and after adjoining multipliers. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {m : ℕ} (h : Poly Ω m)
local notation "S" => multiplierChartAlgebra (L:=L) h
local notation "U" => Localization.Away h
local notation "A" n:arg => ↥(multiplierRing (S) n)
local notation "pr" n:arg => multiplierSpec (multiplierGround (S) n)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=S) (multiplierChartGround (L:=L) h)

theorem multiplierChart_notProper (nz : h≠0) (pos : 0 < m) (n : ℕ) :
    ¬ IsProper ((pr n) ≫ (g)) := by
  let v := multiplierGround (S) n
  let c := (v.comp (multiplierChartGround (L:=L) h)).toRingHom
  let : Algebra Ω (A n) := c.toAlgebra
  let u := algebraMap (Poly Ω m) (U)
  let e : Poly Ω m →ₐ[Ω] (A n) := {
    toRingHom := v.toRingHom.comp u
    commutes' := fun x ↦ congrArg v (IsScalarTower.algebraMap_apply Ω (Poly Ω m) (U) x).symm }
  have injV : Function.Injective v := by
    intro x y eq
    apply MvPolynomial.C_injective (Fin n) (S)
    apply (multiplierCoordinates (S) n).injective
    rw [multiplierCoordinates_C,multiplierCoordinates_C]
    exact eq
  have inj : Function.Injective e := injV.comp
    (IsLocalization.injective (U) (powers_le_nonZeroDivisors_of_noZeroDivisors nz))
  intro hp
  have fin : IsFinite ((pr n) ≫ (g)) := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hp,inferInstance⟩
  rw [←multiplierSpec_comp] at fin
  have : Module.Finite Ω (A n) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp fin)
  let i : Fin m := ⟨0,pos⟩
  exact MvPolynomial.transcendental_X Ω i ((isAlgebraic_algHom_iff e inj).mp (Algebra.IsAlgebraic.isAlgebraic (e (X i))))

theorem multiplierChart_boundary (nz : h≠0) (pos : 0 < m) (n : ℕ)
    (j : CompactificationOf (Over.mk ((pr n) ≫ (g)))) :
    ∃ x ∈ closure (Set.range j.immersion),x ∉ Set.range j.immersion := by
  by_contra! all
  have closed : IsClosed (Set.range j.immersion) := closure_subset_iff_isClosed.mp (fun x hx ↦ all x hx)
  have : IsClosedImmersion j.immersion := IsClosedImmersion.of_isPreimmersion j.immersion closed
  apply multiplierChart_notProper (L:=L) h nz pos n
  rw [←j.immersion_toBase]
  infer_instance

end DimensionGrowth.BettiPhaseGraph
