/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalScalarCoordinateRing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPhaseCoordinatePullback

/-! The coordinate change from the original rank definition to the entire free-coordinate family
over the chart of permissible parameters. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
variable (D : Chart (Alg k) (t+2))
variable (den : D.inequations = [])
variable (equations : chartEquations D = vanishingIdeal (Alg k) (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair))

/-- Isomorphism from the actual original coordinate ring to the chart on
which the absolute integration theorem is stated. -/
def originalScalarChartRing (D : Chart (Alg k) (t+2)) (den : D.inequations = [])
    (eq : chartEquations D = vanishingIdeal (Alg k) (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair)) : (fourierComponentRing (E.originalScalarDomain h pair)) ≃+* Poly (chartRing D) f := by
  let b : chartRing D ≃+* fourierComponentRing (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair) := reducedParameterRing D (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair) den eq
  exact (E.originalScalarCoordinateRing h pair).trans (MvPolynomial.mapEquiv (Fin f) b.symm)


theorem originalScalarChartRing_mk (P : Poly (Alg k) (2+n)) :
    (E.originalScalarChartRing h pair D den equations) ((Ideal.Quotient.mk (vanishingIdeal (Alg k) (E.originalScalarDomain h pair))) P) = MvPolynomial.map (chartMap D) (E.scalarFramePolynomialEquiv P) := by
  let b := reducedParameterRing D (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair) den equations
  change MvPolynomial.map b.symm.toRingHom (E.originalScalarCoordinateRing h pair ((Ideal.Quotient.mk (vanishingIdeal (Alg k) (E.originalScalarDomain h pair))) P)) = _
  rw [E.originalScalarCoordinateRing_mk,MvPolynomial.map_map]
  apply congrArg (fun g ↦ MvPolynomial.map g (E.scalarFramePolynomialEquiv P))
  exact RingHom.ext fun p ↦ b.symm_apply_eq.mpr (reducedParameterRing_chartMap D (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair) den equations p).symm

theorem originalScalarChartRing_base (r : (Alg k)) :
    (E.originalScalarChartRing h pair D den equations) ((Ideal.Quotient.mk (vanishingIdeal (Alg k) (E.originalScalarDomain h pair))) (MvPolynomial.C r)) = MvPolynomial.C (chartMap D (MvPolynomial.C r)) := by
  rw [E.originalScalarChartRing_mk]
  suffices same : E.scalarFramePolynomialEquiv (MvPolynomial.C r) = MvPolynomial.C (MvPolynomial.C r) by
    rw [same,MvPolynomial.map_C]
  apply E.scalarFramePolynomialEquiv.symm.injective
  rw [E.scalarFramePolynomialEquiv.symm_apply_apply]
  apply MvPolynomial.funext
  intro x
  let y := E.scalarFrameEquiv.symm x
  let a : Vec (Alg k) f := front y
  let z : Vec (Alg k) (t+2) := back y
  have ex : E.scalarLift a z = x := (E.scalarFrameEquiv_append a z).symm.trans
    ((congrArg E.scalarFrameEquiv (show Fin.append a z = y from Fin.append_castAdd_natAdd)).trans (E.scalarFrameEquiv.apply_symm_apply x))
  rw [←ex,←E.scalarFramePolynomial_eval (E.scalarFramePolynomialEquiv.symm (MvPolynomial.C (MvPolynomial.C r))),
    E.scalarFramePolynomialEquiv.apply_symm_apply]
  simp

theorem originalScalarChartRing_phase :
    (E.originalScalarChartRing h pair D den equations) ((Ideal.Quotient.mk (vanishingIdeal (Alg k) (E.originalScalarDomain h pair))) (geometric (E.originalScalarPolynomial h l))) =
      MvPolynomial.map (chartMap D) (E.freeVariablePolynomial h l) := by
  rw [E.originalScalarChartRing_mk,E.scalarFramePolynomial_phase]

variable [Fintype k] [Nontrivial (fourierComponentRing (E.originalScalarDomain h pair))] [Nontrivial (chartRing D)]
attribute [local instance] chartCoefficientAlgebra

/-- The integral diagram used in the original geometric rank pulls back
to the prescribed phase diagram of the full free chart. -/
@[no_expose] def originalScalarChartTower :
    letI : Algebra k (fourierComponentRing (E.originalScalarDomain h pair)) := ((algebraMap (Alg k) (fourierComponentRing (E.originalScalarDomain h pair))).comp (algebraMap k (Alg k))).toAlgebra
    fourierIntegralLevelDiagram (k := k) (A := (fourierComponentRing (E.originalScalarDomain h pair))) ((Ideal.Quotient.mk (vanishingIdeal (Alg k) (E.originalScalarDomain h pair))) (geometric (E.originalScalarPolynomial h l))) ⋙
      arithmeticPullback (Spec.map (CommRingCat.ofHom (E.originalScalarChartRing h pair D den equations).toRingHom)) (ModuleCat.{0} (Integral k)) ≅
      fourierIntegralLevelDiagram (k := k) (A := Poly (chartRing D) f) (MvPolynomial.map (chartMap D) (E.freeVariablePolynomial h l)) := by
  letI : Algebra k (fourierComponentRing (E.originalScalarDomain h pair)) := ((algebraMap (Alg k) (fourierComponentRing (E.originalScalarDomain h pair))).comp (algebraMap k (Alg k))).toAlgebra
  let b := Spec.map (CommRingCat.ofHom ((chartMap D).comp MvPolynomial.C))
  have : LocallyOfFiniteType b := chartParameter_locallyOfFiniteType D
  have : LocallyOfFiniteType (freeChartProjection D f) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType (chartRing D) (Poly (chartRing D) f)))
  have : IsNoetherian (affineFreeChart D f) := { __ := LocallyOfFiniteType.isLocallyNoetherian (freeChartProjection D f ≫ b) }
  exact phaseCoordinatePullback (E.originalScalarChartRing h pair D den equations).toRingHom (fun r ↦ E.originalScalarChartRing_base h pair D den equations (algebraMap k (Alg k) r))
    _ _ (E.originalScalarChartRing_phase h l pair D den equations)

end DimensionGrowth.Endpoint
