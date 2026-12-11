/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionChartBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionChartDimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! The structure map of the original multiplier chart is smooth of the
sum of the numbers of original and multiplier variables. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {m : ℕ} (h : Poly Ω m) (n : ℕ)
local notation "chart" => multiplierChartAlgebra (L:=L) h
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "base" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) h)

theorem multiplierChart_ambientSmooth : SmoothOfRelativeDimension (m+n) ((pr) ≫ (base)) := by
  let loc := Spec.algebraMap (Poly Ω m) (chart)
  have : IsOpenImmersion loc := IsOpenImmersion.of_isLocalization h
  have eq : loc ≫ Spec.algebraMap Ω (Poly Ω m) = (base) := by
    unfold loc Spec.algebraMap
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq Ω (Poly Ω m) (Localization.Away h)).symm)
  have : SmoothOfRelativeDimension m (Spec.algebraMap Ω (Poly Ω m)) := smoothOfRelativeDimension_specMap_C Ω m
  have : SmoothOfRelativeDimension m (base) := eq ▸ SmoothOfRelativeDimension.etale_comp m loc _
  let e := multiplierCoordinates (chart) n
  let b := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso b := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))
  let t := Spec.algebraMap (chart) (Poly (chart) n)
  have pEq : b ≫ t = (pr) := by
    unfold b t Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (multiplierCoordinates_C (chart) n)))
  have : SmoothOfRelativeDimension n t := smoothOfRelativeDimension_specMap_C (chart) n
  have : SmoothOfRelativeDimension n (pr) := pEq ▸ SmoothOfRelativeDimension.etale_comp n b t
  rw [Nat.add_comm]
  infer_instance

end DimensionGrowth.BettiPhaseGraph
