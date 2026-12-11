/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelSpatial
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationPoint
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationPoint

/-! The closed parameter fibres of the localized family are the genuine
marked arithmetic charts, with the prescribed section map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open BettiIncidenceBaseChange GenericFlag
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ} (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j})
variable (e : Fin (d+1) ≃ Option (Fin d)) (Ω : Type) [Field Ω]
local notation "params" => MvPolynomial (Fin (d+1)) Ω
local notation "vars" => (X : Fin (d+1) → params)
local notation "sp" g:arg => Spec.map (CommRingCat.ofHom g)
variable (v : Fin (d+1)) (w : Fin d) (mark : e v = some w) (y : Fin (d+1) → Ω)
local notation "ε" => spatialParameterValue Ω (d+1) y
local notation "pr" z:arg => Spec.algebraMap Ω (signedCoordinateRing Ω z)
local notation "fibre" z:arg => sp (markedChartBaseChange z (ε))
local notation "sec" => sp (markedChartSection j a e (vars) w v mark)
local notation "geom" => sp (markedSectionMap j a e y v w mark).toRingHom

theorem markedClosedAmbientSquare :
    IsPullback (fibre v) (pr v) (markedChartStructure params v) (normalizedParameter Ω y) := by
  rw [← markedChartStructure_model]
  exact markedChartBaseChange_isPullback v (ε)

theorem markedClosedSectionStructure : (geom) ≫ (pr v) = (pr w) := by
  rw [← markedChartStructure_model,← markedChartStructure_model,← markedChartSection_model,
    markedChartSection_structure]

theorem markedClosedSectionSquare :
    IsPullback (fibre w) ((geom) ≫ (pr v)) ((sec) ≫ markedChartStructure params v) (normalizedParameter Ω y) := by
  rw [markedClosedSectionStructure, markedChartSection_structure, ← markedChartStructure_model]
  exact markedChartBaseChange_isPullback w (ε)

theorem markedClosedSection_comm : (fibre w) ≫ (sec) = (geom) ≫ (fibre v) := by
  rw [← markedChartSection_model, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (X v : MvPolynomial (Fin (d+1)) params))
  apply RingHom.ext
  intro P
  change markedChartBaseChange w (ε) (markedChartSection j a e (vars) w v mark (algebraMap _ _ P)) =
    markedChartSection j a e y w v mark (markedChartBaseChange v (ε) (algebraMap _ _ P))
  simp only [markedChartSection,markedChartBaseChange,principalChartMap_apply]
  apply congrArg (algebraMap (MvPolynomial (Fin d) Ω) _)
  change map (ε) (sectionAffineMap j a e (vars) P) = sectionAffineMap j a e y (map (ε) P)
  have ev : (ε) ∘ (vars) = y := funext fun z ↦ aeval_X y z
  simpa only [ev] using sectionAffineMap_changeCoefficients j a e (vars) (ε) P

/-- The spatial morphism of the total family to a finite model factors
through the marked spatial chart over the algebraic closure. -/
theorem markedTotal_spatial_map (L : Type) [Field L] [Algebra L Ω] :
    sp (markedChartBaseChange v (spatialParameterCoefficients L Ω (d+1))) =
      sp (markedChartBaseChange v (C : Ω →+* params)) ≫ sp (signedCoordinateChange L Ω v).toRingHom := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (X v : Poly L (d+1)))
  apply RingHom.ext
  intro P
  change markedChartBaseChange v (spatialParameterCoefficients L Ω (d+1)) (algebraMap (Poly L (d+1)) _ P) =
    markedChartBaseChange v (C : Ω →+* params) (signedCoordinateChange L Ω v (algebraMap (Poly L (d+1)) _ P))
  simp only [signedCoordinateChange_polynomial,markedChartBaseChange,principalChartMap_apply]
  apply congrArg
  exact (map_map (algebraMap L Ω) (C : Ω →+* params) P).symm

end DimensionGrowth.BettiPhaseGraph
