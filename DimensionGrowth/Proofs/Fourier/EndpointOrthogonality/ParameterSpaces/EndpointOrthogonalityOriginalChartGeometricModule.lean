/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalChartOpenPoints
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySupportedGeometricRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactRanks

/-! The full masked free chart computes the geometric compact module in
the original endpoint rank, in all dimensions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections FourierConstructibleCurve EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n) (pair : Bool)
    (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)] (den : D.inequations = [])
    (eqs : chartEquations D = vanishingIdeal (Alg k) (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair))
    (O : (Spec (.of (chartRing D))).Opens)
    (points : ∀ (a : Vec (Alg k) f) z, E.scalarLift a z ∈ E.originalScalarDomain h pair ↔ z ∈ chartOpenPoints D O)
    (size : ∃ b, complexity E.openSet b) (pt : (E.originalScalarDomain h pair).Nonempty)
local notation "origSet" => E.originalScalarDomain h pair
local notation "origRing" => fourierComponentRing (origSet)
local notation "origMk" => Ideal.Quotient.mk (vanishingIdeal (Alg k) (origSet))
local notation "chartPoly" => MvPolynomial.map (chartMap D) (E.freeVariablePolynomial h l)

include pt den eqs points in
theorem originalChart_displacedPolynomialModule (v : Vec k n) (C : TauCeti.Compactification (affineChartStructuralMap D f))
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Nonempty ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
      ((fourierIntegralLevelDiagram (k := k) (MvPolynomial.map (chartMap D) (E.freeVariablePolynomial v l)) ⋙ parameterOpenCut (freeChartProjection D f ⁻¹ᵁ O) (Integral k)) ⋙
        fourierCompactModuleFunctor C.j (Integral k) d)) ≅ geometricPolynomialCompactModule (origSet) (geometric (E.originalScalarPolynomial v l))
          (E.scalarDomain_constructible h pair size) odd ι ψ d) := by
  letI : Nontrivial (origRing) := (evaluation (origSet) ⟨_,zeroLocus_vanishingIdeal_le _ pt.choose_spec⟩).toRingHom.domain_nontrivial
  letI : Algebra k (origRing) := ((algebraMap (Alg k) (origRing)).comp (algebraMap k (Alg k))).toAlgebra
  let e := E.originalScalarChartRing h pair D den eqs
  let i := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ e.symm.surjective
  have base (r : Alg k) : e.symm (MvPolynomial.C (chartMap D (MvPolynomial.C r))) = (origMk) (MvPolynomial.C r) :=
    e.symm_apply_eq.mpr (E.originalScalarChartRing_base h pair D den eqs r).symm
  have baseMap : i ≫ affineChartStructuralMap D f = Spec.algebraMap (Alg k) (origRing) := by
    unfold affineChartStructuralMap i
    rw [←Spec.map_comp,←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext base
  have inside : (freeChartProjection D f ⁻¹ᵁ O).1 ⊆ Set.range i := by
    intro x _
    exact ⟨PrimeSpectrum.comap e.toRingHom x,PrimeSpectrum.ext (Ideal.ext fun a ↦ by
      change e (e.symm a) ∈ x.asIdeal ↔ a ∈ x.asIdeal
      rw [e.apply_symm_apply])⟩
  let P := geometric (E.originalScalarPolynomial v l)
  let Q := MvPolynomial.map (chartMap D) (E.freeVariablePolynomial v l)
  have phase : e.symm Q = (origMk) P := by
    apply e.symm_apply_eq.mpr
    change _ = E.originalScalarChartRing h pair D den eqs ((origMk) P)
    rw [E.originalScalarChartRing_mk,E.scalarFramePolynomial_phase]
  let comp := phaseCoordinatePullback (k := k) e.symm.toRingHom (fun x ↦ base (algebraMap k (Alg k) x))
    Q _ phase
  exact supportedGeometricRank (origSet) P (E.scalarDomain_constructible h pair size) pt
    (affineChartStructuralMap D f) i baseMap _ inside (E.originalScalarChartOpen_point h pair D den eqs O points)
    _ comp C curves odd ι ψ d


include pt den eqs points in
theorem originalChart_geometricModule (C : TauCeti.Compactification (affineChartStructuralMap D f))
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Nonempty ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
      ((fourierIntegralLevelDiagram (k := k) (chartPoly) ⋙ parameterOpenCut (freeChartProjection D f ⁻¹ᵁ O) (Integral k)) ⋙
        fourierCompactModuleFunctor C.j (Integral k) d)) ≅ E.originalScalarCompactModule h l pair size odd ι ψ d) :=
  E.originalChart_displacedPolynomialModule h l pair D den eqs O points size pt h C curves odd ι ψ d

end DimensionGrowth.Endpoint
