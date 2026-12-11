/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticChart
import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseFibre
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! Scalar extension of the marked coordinate chart preserves the puncture
and the entire phase, and the chart is smooth of its indicated dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (M Ω : Type) [Field M] [Field Ω] [Algebra M Ω] {d : ℕ} (v : Fin d)
local notation "P" R:arg => Poly R d
local notation "marked" R:arg => signedCoordinateRing R v
local notation "loc" R:arg => algebraMap (P R) (marked R)
local notation "φ" => MvPolynomial.mapAlgHom (σ:=Fin d) (Algebra.ofId M Ω)

def signedCoordinateChange : (marked M) →ₐ[M] (marked Ω) := by
  let g := (IsScalarTower.toAlgHom M (P Ω) (marked Ω)).comp (φ)
  have eq : g (X v) = (loc Ω) (X v) := by simp [g, MvPolynomial.mapAlgHom_apply]
  exact IsLocalization.Away.liftAlgHom (S:=marked M) (X v) (f:=g) (eq ▸ IsLocalization.Away.algebraMap_isUnit (S:=marked Ω) (X v))

theorem signedCoordinateChange_polynomial (f : P M) : signedCoordinateChange M Ω v ((loc M) f) = (loc Ω) ((φ) f) := by
  unfold signedCoordinateChange
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem signedCoordinate_structure : Spec.algebraMap (P M) (marked M) ≫ Spec.algebraMap M (P M) = Spec.algebraMap M (marked M) := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq M (P M) (marked M)).symm)

theorem signedCoordinate_smooth : SmoothOfRelativeDimension d (Spec.algebraMap M (marked M)) := by
  have : IsOpenImmersion (Spec.algebraMap (P M) (marked M)) := IsOpenImmersion.of_isLocalization (X v)
  have : SmoothOfRelativeDimension d (Spec.algebraMap M (P M)) := smoothOfRelativeDimension_specMap_C M d
  rw [← signedCoordinate_structure M v]
  exact SmoothOfRelativeDimension.etale_comp d _ _

theorem signedCoordinateChange_cartesian :
    IsPullback (Spec.map (CommRingCat.ofHom (signedCoordinateChange M Ω v).toRingHom)) (Spec.algebraMap Ω (marked Ω))
      (Spec.algebraMap M (marked M)) (Stacks.Frobenius.specAlgebraMap M Ω) := by
  let ψ := signedCoordinateChange M Ω v
  let b := (φ).toRingHom
  have : IsLocalization ((Submonoid.powers (X v : P M)).map b) (marked Ω) := by
    rw [Submonoid.map_powers, show b (X v) = X v by simp [b]]
    infer_instance
  let top := (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization b ψ.toRingHom
    (RingHom.ext (signedCoordinateChange_polynomial M Ω v)) (Submonoid.powers (X v)))).flip
  let bottom : IsPullback (Spec.map (CommRingCat.ofHom b)) (Spec.algebraMap Ω (P Ω)) (Spec.algebraMap M (P M))
      (Stacks.Frobenius.specAlgebraMap M Ω) := (isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (algebraMap M Ω) (Fin d))).flip
  rw [← signedCoordinate_structure M v,← signedCoordinate_structure Ω v]
  exact top.paste_vert bottom

end DimensionGrowth.BettiPhaseGraph
