/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityChartOpenReducedClosure
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPhaseCoordinatePullback
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySupportedGeometricRank

/-! The residual geometric rank on the actual open of the possibly
nonreduced affine incidence scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections FourierConstructibleCurve EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] Endpoint.chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m : ℕ} (D : Chart (Alg k) m) [Nontrivial (chartRing D)]
    (S : Set (Vec (Alg k) m)) (O : (Spec (.of (chartRing D))).Opens) (den : D.inequations = [])
    (pts : chartOpenPoints D O = S) (P : Poly (Alg k) m) (cx : ∃ b, complexity S b) (pt : S.Nonempty)

include den pts pt in
/-- No reduction of the incidence equations is required in the character
shift. The masked chart computes precisely the geometric module of its
coordinate-point support, including its actual integral precision tower. -/
theorem residualChart_geometricModule
    (C : TauCeti.Compactification (Spec.map (CommRingCat.ofHom ((chartMap D).comp MvPolynomial.C))))
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Nonempty ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
      ((fourierIntegralLevelDiagram (k := k) (chartMap D P) ⋙ parameterOpenCut O (Integral k)) ⋙
        fourierCompactModuleFunctor C.j (Integral k) d)) ≅ geometricPolynomialCompactModule S P cx odd ι ψ d) := by
  letI : Nontrivial (fourierComponentRing S) :=
    (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  letI : Algebra k (fourierComponentRing S) := ((algebraMap (Alg k) (fourierComponentRing S)).comp (algebraMap k (Alg k))).toAlgebra
  let q := chartOpenClosureMap D S O den pts
  let i := Spec.map (CommRingCat.ofHom q)
  let b := Spec.map (CommRingCat.ofHom ((chartMap D).comp MvPolynomial.C))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ (chartOpenClosureMap_surjective D S O den pts)
  have baseMap : i ≫ b = Spec.algebraMap (Alg k) (fourierComponentRing S) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x ↦ chartOpenClosureMap_poly D S O den pts (MvPolynomial.C x)
  have : IsNoetherian (Spec (.of (fourierComponentRing S))) := inferInstance
  let e := phaseCoordinatePullback (k := k) q (fun x ↦ chartOpenClosureMap_poly D S O den pts (MvPolynomial.C (algebraMap k (Alg k) x)))
    (chartMap D P) _ (chartOpenClosureMap_poly D S O den pts P)
  exact supportedGeometricRank S P cx pt b i baseMap O (chartOpenClosure_contains D S O den pts)
    (chartOpenClosure_point D S O den pts) _ e C curves odd ι ψ d

include den pts in
/-- Also covers an open disjoint from every component of a nonempty
incidence scheme. Then the masked diagram is zero in every degree. -/
theorem residualChart_geometricModule_all
    (C : TauCeti.Compactification (Spec.map (CommRingCat.ofHom ((chartMap D).comp MvPolynomial.C))))
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Nonempty ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
      ((fourierIntegralLevelDiagram (k := k) (chartMap D P) ⋙ parameterOpenCut O (Integral k)) ⋙
        fourierCompactModuleFunctor C.j (Integral k) d)) ≅ geometricPolynomialCompactModule S P cx odd ι ψ d) := by
  classical
  by_cases nonempty : S.Nonempty
  · exact residualChart_geometricModule D S O den pts P cx nonempty C curves odd ι ψ d
  let A := fourierComponentRing S
  have : Subsingleton A := Ideal.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr (fun p _ z hz ↦ (nonempty ⟨z,hz⟩).elim))
  have outside (x : Spec (.of (chartRing D))) : x ∉ Set.range O.ι := by
    rintro ⟨y,rfl⟩
    obtain ⟨z,_⟩ := chartOpenClosure_contains D S O den pts y.2
    exact (inferInstance : IsEmpty (PrimeSpectrum A)).false z
  let T := fourierIntegralLevelDiagram (k := k) (chartMap D P)
  let F := T ⋙ parameterOpenCut O (Integral k)
  let H := fourierCompactModuleFunctor C.j (Integral k) d
  have hz (a : ℕᵒᵖ) : IsZero (F.obj a) := geometricStalks_conservative.isZero_iff.mpr
    (fun x ↦ extensionByZero_boundary O.ι _ x (outside x))
  have zero : IsZero (F ⋙ H) := (Functor.isZero_iff _).mpr (fun a ↦ H.map_isZero (hz a))
  rw [geometricPolynomialCompactModule,dite_eq_right nonempty]
  exact ⟨((ModuleCat.extendScalars (specialize k ι ψ)).map_isZero ((limit.isLimit _).isZero_pt zero)).isoZero⟩

end DimensionGrowth.EndpointOrthogonality
