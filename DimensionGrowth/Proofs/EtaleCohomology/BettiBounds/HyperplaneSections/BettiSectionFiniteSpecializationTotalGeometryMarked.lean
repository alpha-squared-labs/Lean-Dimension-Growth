/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyPrincipal
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFiniteSpecializationTotalGeometry
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! Smooth geometry over the ground field and relative compactifications of
the hyperplane family on which one spatial coordinate is inverted. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.BettiIncidenceBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Ω : Type) [Field Ω] (m : ℕ) {d : ℕ}
variable (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j}) (e : Fin (d+1) ≃ Option (Fin d))
local notation "params" => MvPolynomial (Fin m) Ω
variable (u : Fin (d+1) → MvPolynomial (Fin m) Ω) (w : Fin d) (v : Fin (d+1)) (hv : e v = some w)
local notation "inc" => Spec.map (CommRingCat.ofHom (markedChartSection (R:=MvPolynomial (Fin m) Ω) j a e u w v hv))

/-- Inverting the surviving spatial coordinate on both total spaces
preserves smoothness and gives compactifiable structure maps to the
same parameter space. -/
theorem markedSectionTotalGeometry :
    SectionFamilyTotalGeometry (inc) (markedChartStructure params v) (Spec.algebraMap Ω params) (m+d) := by
  have : SmoothOfRelativeDimension (d+1) (markedChartStructure params v) := markedChart_smooth _ _
  have : SmoothOfRelativeDimension d ((inc) ≫ markedChartStructure params v) := by
    rw [markedChartSection_structure]
    exact markedChart_smooth _ _
  have : SmoothOfRelativeDimension m (Spec.algebraMap Ω params) := smoothOfRelativeDimension_specMap_C _ _
  exact sectionFamilyTotalGeometry_of_affine _ _ _ d m

end DimensionGrowth.BettiIncidenceBaseChange
