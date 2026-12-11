/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelPrincipal
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelSpatialCoefficients
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules

/-! The spatial projection to the original finite model and the finite-level
coefficient after specializing all hyperplane parameters. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open BettiIncidenceBaseChange EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard sectionRestrictionPush sectionRestrictionSheaf
  restrictionPolyIntegrallyClosed sectionRestrictionPolyNoeth restrictionMarkedIntegrallyClosed sectionRestrictionMarkedNoeth
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (m : ℕ)

local notation "coeffMap" => spatialParameterCoefficients L Ω m
local notation "ε" y:arg => spatialParameterValue Ω m y
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- Spatial specialization on the actual principal open preserves the
inverted variable, as well as the ambient affine coordinates. -/
theorem marked_spatial_fibre {t : ℕ} (v : Fin t) (y : Fin m → Ω) :
    (sp (markedChartBaseChange v (ε y))) ≫ (sp (markedChartBaseChange v (coeffMap))) =
      sp (signedCoordinateChange L Ω v).toRingHom := by
  rw [← Spec.map_comp, ← markedChartBaseChange_model]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (X v : Poly L t))
  apply RingHom.ext
  intro P
  change markedChartBaseChange v (ε y) (markedChartBaseChange v (coeffMap) (algebraMap (Poly L t) _ P)) =
    markedChartBaseChange v (algebraMap L Ω) (algebraMap (Poly L t) _ P)
  simp only [markedChartBaseChange,principalChartMap_apply,map_map,spatialParameterValue_comp_coefficients]

local notation "B" => parameterSite
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "pb" R:arg f:arg => etaleModuleInverseImage.{0,0} R f
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) [Fintype L] [Algebra k L]

/-- The corresponding finite-level comparison on the marked geometric
chart includes the original quadratic twist. -/
def marked_spatial_fibre_level {t : ℕ} (y : Fin m → Ω) (v : Fin t) (P : Poly L t)
    (x : GeometricPoint (Spec (.of (signedCoordinateRing L v)))) (odd : ringChar L ≠ 2) (n : ℕ) :
    (pb (Λ n) (sp (markedChartBaseChange v (ε y)))).obj ((pb (Λ n) (sp (markedChartBaseChange v (coeffMap)))).obj
      (LAdicSheaf.etaleLevel (B) ((B).obj (Spec (.of (signedCoordinateRing L v))) (signedCoordinate_small v (B))) 2
        (signedOrderAdicSheaf (L:=L) ι ψ (algebraMap (Poly L t) (signedCoordinateRing L v) P)
          (algebraMap (Poly L t) (signedCoordinateRing L v) (X v)) (IsLocalization.Away.algebraMap_isUnit _)
          (signedCoordinate_two v odd) x (B) _) n)) ≅ signedModelLevel ι ψ L Ω v P x odd n :=
  ((etaleModuleInverseImageCompIso (Λ n) _ _).app _).symm ≪≫
    eqToIso (congrArg (fun f ↦ (pb (Λ n) f).obj _) (marked_spatial_fibre L Ω m v y))

end DimensionGrowth.BettiPhaseGraph
