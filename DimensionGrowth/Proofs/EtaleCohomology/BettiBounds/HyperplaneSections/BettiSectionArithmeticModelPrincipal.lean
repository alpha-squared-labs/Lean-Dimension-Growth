/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyPrincipal
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelCoordinates

/-! The principal open used over the parameter ring restricts to the same
localized morphisms as the arithmetic signed chart after specialization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open BettiIncidenceBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {d : ℕ}

theorem markedChartBaseChange_model (v : Fin d) :
    markedChartBaseChange v (algebraMap L Ω) = (signedCoordinateChange L Ω v).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X v : Poly L d))
  apply RingHom.ext
  intro P
  exact (principalChartMap_apply _ _ _ (MvPolynomial.map_X (algebraMap L Ω) v) P).trans (signedCoordinateChange_polynomial L Ω v P).symm

theorem markedChartSection_model (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j})
    (e : Fin (d+1) ≃ Option (Fin d)) (u : Fin (d+1) → L) (w : Fin d) (v : Fin (d+1)) (h : e v = some w) :
    markedChartSection j a e u w v h = (markedSectionMap j a e u v w h).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X v : Poly L (d+1)))
  apply RingHom.ext
  intro P
  exact (principalChartMap_apply _ _ _ (sectionAffineMap_mark j a e u v w h) P).trans (markedSectionMap_polynomial j a e u v w h P).symm

theorem markedChartStructure_model (v : Fin d) :
    markedChartStructure L v = Spec.algebraMap L (signedCoordinateRing L v) :=
  signedCoordinate_structure L v

end DimensionGrowth.BettiPhaseGraph
