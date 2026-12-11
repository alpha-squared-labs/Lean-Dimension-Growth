/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenMapCanonicalCut
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallBoundaryShift
import Mathlib.RingTheory.Spectrum.Prime.Polynomial

/-! On the original endpoint in its actual coordinates, every layer of the
canonical constructible cut is pulled back from the zero-section parameters. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Topology
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality Deligne BettiPhaseGraph CurveMarkedIdeal FourierConstructibleCurve EtaleCompactSections
  EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)
local notation "Ω" => Alg k
local notation "A" m:arg => Spec (.of (Poly Ω m))

/-- The map to the two original scalar parameters and the normal coordinates.
Its fibres are the free affine f-spaces in the given geometric frame. -/
def scalarParameterProjection : (A (2+n)) ⟶ (A (t+2)) :=
  Spec.map (CommRingCat.ofHom E.scalarFramePolynomialEquiv.symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ:=Fin f) (R:=Poly Ω (t+2))))

theorem scalarParameterProjection_open : IsOpenMap E.scalarParameterProjection :=
  MvPolynomial.isOpenMap_comap_C.comp
    (PrimeSpectrum.homeomorphOfRingEquiv E.scalarFramePolynomialEquiv).isOpenMap

theorem scalarParameterProjection_point (a : Vec Ω f) (z : Vec Ω (t+2)) :
    E.scalarParameterProjection (parameterPoint (aeval (E.scalarLift a z))) = parameterPoint (aeval z) := by
  apply PrimeSpectrum.ext
  ext P
  change eval (E.scalarLift a z) (E.scalarFramePolynomialEquiv.symm (MvPolynomial.C P))=0 ↔ eval z P=0
  rw [←E.scalarFramePolynomial_eval _ a z,E.scalarFramePolynomialEquiv.apply_symm_apply,eval₂_C]

variable (h : Vec k n) (pair : Bool)
local notation "S" => E.originalScalarDomain h pair
local notation "T" => E.scalarZeroSection ⁻¹' (S)

theorem scalarParameterProjection_canonicalCut (size : ∃ b, complexity E.openSet b) (d : ℕ) :
    (canonicalSupportCut Ω (T) d).pull E.scalarParameterProjection=canonicalSupportCut Ω (S) d := by
  obtain ⟨c,hc⟩ := E.scalarDomain_constructible h pair size
  obtain ⟨w,zs,_,_,sub,_,rule⟩ := boundedZeroPatterns (complexity_linearPullback E.scalarZeroSection hc)
  let W := polynomialPatternLocus w zs
  have points (z : Vec Ω (t+2)) : parameterPoint (aeval z) ∈ W ↔ z ∈ T := by rw [rule z];rfl
  apply canonicalSupportCut_pull_of_open _ _ _ E.scalarParameterProjection_open W
    (polynomialPatternLocus_constructible w zs sub) points _ d
  intro x
  let y := E.scalarFrameEquiv.symm x
  let a : Vec Ω f := front y
  let z : Vec Ω (t+2) := back y
  have eq : E.scalarLift a z=x := (E.scalarFrameEquiv_append a z).symm.trans
    ((congrArg E.scalarFrameEquiv (show Fin.append a z=y from Fin.append_castAdd_natAdd)).trans
      (E.scalarFrameEquiv.apply_symm_apply x))
  rw [←eq,E.scalarParameterProjection_point,points]
  exact (E.scalarLift_domain h (0 : Vec k n) pair 0 z).trans (E.scalarLift_domain h 0 pair a z).symm

/-- Every chart over the endpoint's reduced closure, including the signed
unit chart, uses the pullback of the parameter tree before applying the
coefficient functor. -/
theorem scalarParameterProjection_chartCut (size : ∃ b, complexity E.openSet b)
    {X : Scheme.{0}} (j : X ⟶ Spec (.of (fourierComponentRing (S)))) :
    chartSupportCut (S) j=(canonicalSupportCut Ω (T) (2+n+1)).pull
      (supportChartMap (S) j ≫ E.scalarParameterProjection) := by
  rw [←OpenClosedCut.pull_comp,E.scalarParameterProjection_canonicalCut h pair size]
  rfl

/-- The additive or signed input diagram can be arbitrary. All its precision
maps are retained in this equality of compact cohomology diagrams. -/
theorem scalarParameterProjection_compactDiagram (size : ∃ b, complexity E.openSet b)
    {X Y : Scheme.{0}} (j : X ⟶ Spec (.of (fourierComponentRing (S)))) (v : X ⟶ Y) [IsOpenImmersion v]
    {J : Type} [SmallCategory J] (R : Type) [CommRing R] (D : J ⥤ ModSheaf X R) (d : ℕ) :
    (D ⋙ chartSelector (S) j R) ⋙ fourierCompactModuleFunctor v R d =
    (D ⋙ ((canonicalSupportCut Ω (T) (2+n+1)).pull (supportChartMap (S) j ≫ E.scalarParameterProjection)).selector R) ⋙
      fourierCompactModuleFunctor v R d := by
  change (D ⋙ (chartSupportCut (S) j).selector R) ⋙ _ = _
  rw [E.scalarParameterProjection_chartCut h pair size]

variable [Fintype k] (l : Vec k n) (size : ∃ b, complexity E.openSet b)
local notation "Q" => fourierComponentRing (S)
local notation "M" pt:arg => polynomialConstructibleModel (S) (geometric (E.originalScalarPolynomial h l))
  (E.scalarDomain_constructible h pair size) pt

/-- The actual original compact rank module is computed by the parameter
cut on every proper compactification, in every cohomological degree. -/
theorem originalScalarCompact_onParameterTree (pt : (S).Nonempty)
    (C : TauCeti.Compactification (Spec.algebraMap Ω (Q)))
    (odd : ringChar k≠2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (q : ℕ) :
    let : Nontrivial (Q) := (evaluation (S) ⟨_,zeroLocus_vanishingIdeal_le _ pt.choose_spec⟩).toRingHom.domain_nontrivial
    let := ((algebraMap Ω (Q)).comp (algebraMap k Ω)).toAlgebra
    Nonempty (E.originalScalarCompactModule h l pair size odd ι ψ q ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
        ((fourierIntegralLevelDiagram (k:=k) (M pt).phase ⋙
          ((canonicalSupportCut Ω (T) (2+n+1)).pull (supportChartMap (S) (𝟙 _) ≫ E.scalarParameterProjection)).selector
            (Integral k)) ⋙ fourierCompactModuleFunctor C.j (Integral k) q))) := by
  let : Nontrivial (Q) := (evaluation (S) ⟨_,zeroLocus_vanishingIdeal_le _ pt.choose_spec⟩).toRingHom.domain_nontrivial
  let := ((algebraMap Ω (Q)).comp (algebraMap k Ω)).toAlgebra
  let M₀ := M pt
  refine ⟨(geometricPolynomialCompactModule_onConstructibleModel _ _ _ pt odd ι ψ q).some ≪≫
    M₀.compactModuleOnModel_of_curveBaseChange properCurveBaseChange C odd ι ψ q ≪≫
    (ModuleCat.extendScalars _).mapIso (lim.mapIso (eqToIso ?_))⟩
  change (fourierIntegralLevelDiagram (k:=k) M₀.phase ⋙ M₀.phaseChartSelector (R:=Integral k) (𝟙 _)) ⋙
    fourierCompactModuleFunctor C.j (Integral k) q = _
  rw [M₀.phaseChartSelector_eq _ (E.scalarDomain_constructible h pair size).choose_spec]
  exact E.scalarParameterProjection_compactDiagram h pair size _ _ _ _ q

end DimensionGrowth.Endpoint
