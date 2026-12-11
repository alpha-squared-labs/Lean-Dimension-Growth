/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionProjectiveOpen
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationTotalGeometryMarked

/-! Projective incidence, its open complement and the spatial base-change
square for the hyperplane family with a surviving invertible coordinate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.ProjectiveCohomology
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ} (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j})
variable (e : Fin (d+1) ≃ Option (Fin d)) (R : Type) [CommRing R] (v : Fin (d+1))
local notation "params" => MvPolynomial (Fin (d+1)) R
local notation "coeff" => (C : R →+* params)
local notation "vars" => (X : Fin (d+1) → params)
local notation "sp" g:arg => Spec.map (CommRingCat.ofHom g)
local notation "aff" S:arg => indexedChart j.succ (sectionAmbientIndex j a e) S
local notation "H" => projectiveIncidence (vars)
local notation "op" => incidenceComplement (H)

abbrev markedProjectiveSpatialChart := markedChartOpen R v ≫ (aff R)

theorem markedSpatialParameterSquare :
    IsPullback (sp (markedChartBaseChange v (coeff))) (markedProjectiveSpatialChart j a e params v)
      (markedProjectiveSpatialChart j a e R v) (projModelMap (d+1) (coeff)) := by
  let sq := principalChartMap_isPullback (map (coeff) (σ:=Fin (d+1))) (X v) (X v) (map_X (coeff) v)
  exact sq.paste_vert (affineSpatialParameterSquare j a e R)

theorem markedProjectiveSpatialChart_structure :
    markedProjectiveSpatialChart j a e R v ≫ projModelToSpec R (d+1) = markedChartStructure R v := by
  rw [markedProjectiveSpatialChart,Category.assoc,indexedChart_structure]

abbrev markedSectionComplement := (markedProjectiveSpatialChart j a e params v) ⁻¹ᵁ (op)

theorem markedSectionComplement_isPullback :
    IsPullback (markedSectionComplement j a e R v).ι ((markedProjectiveSpatialChart j a e params v) ∣_ (op))
      (markedProjectiveSpatialChart j a e params v) (op).ι :=
  (isPullback_morphismRestrict _ _).flip

variable (w : Fin d) (mark : e v = some w)
theorem markedSectionComplement_ranges :
    Set.range (markedSectionComplement j a e R v).ι.base =
      (Set.range (sp (markedChartSection j a e (vars) w v mark)).base)ᶜ := by
  let sq := (markedChartSection_isPullback j a e (vars) w v mark).paste_vert
    (sectionAffineMap_isPullback j a e (vars))
  exact incidenceComplement_range _ _ _ _ sq.flip

end DimensionGrowth.BettiIncidenceBaseChange
