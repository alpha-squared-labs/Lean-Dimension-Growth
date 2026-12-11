/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleOpenChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOpenCompact
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenGeometricRank
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactOpenCoordinates
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperCurveInput

/-! On a principal open the actual additive and signed compact modules can
be computed on the affine localization. The comparisons commute with the
coefficient reduction maps before taking the limit and specializing. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.ConstructiblePhaseModel
open EtaleCompactSections FourierConstructibleCurve EndpointOrthogonality BettiPhaseGraph KummerSign EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def compactLocalizationTower {X W Y : Scheme.{0}} (O : X.Opens) (e : W ≅ O.toScheme)
    (b : W ⟶ X) (fac : e.hom ≫ O.ι = b) (j : O.toScheme ⟶ Y) [IsOpenImmersion j]
    {R : Type} [CommRing R] {J : Type} [Category J]
    (D : J ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (d : ℕ) :
    D ⋙ etaleModuleOpenRestriction O.ι R ⋙ fourierCompactModuleFunctor j R d ≅
      D ⋙ arithmeticPullback b (ModuleCat.{0} R) ⋙ fourierCompactModuleFunctor (e.hom ≫ j) R d :=
  Functor.isoWhiskerLeft D (Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (ModuleCat.{0} R) O.ι).symm _ ≪≫
    compactOpenCoordinates e O.ι b fac j R d)

variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u v : Vec (Alg k) n → Alg k}
  (P : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
  (g : Poly (Alg k) n)
  (principal : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) S), z.val ∈ S ↔ eval z.val g ≠ 0)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "A" => fourierComponentRing S
local notation "g₀" => Ideal.Quotient.mk (vanishingIdeal Ω S) g
local notation "p₀" => Spec.algebraMap (A) (Localization.Away (g₀))

/-- Realize the actual additive compact module on `Spec A[1/g]`, using any
chosen compactification of the original principal open. -/
@[no_expose] def principalAdditiveCompactIso
    (C : TauCeti.Compactification (P.interiorOpen.ι ≫ Spec.algebraMap Ω (A)))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
    P.compactModule odd ι ψ d ≅ (ModuleCat.extendScalars (specialize k ι ψ)).obj
      (limit (fourierIntegralLevelDiagram (k := k) P.phase ⋙ arithmeticPullback (p₀) (ModuleCat.{0} (Λ)) ⋙
        fourierCompactModuleFunctor ((P.principalInteriorIso g principal).hom ≫ C.j) (Λ) d)) := by
  letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
  have op : IsOpen P.locus := (P.locus_eq_basicOpen_of_principal g principal) ▸ (PrimeSpectrum.basicOpen (g₀)).isOpen
  let e := compactLocalizationTower P.interiorOpen (P.principalInteriorIso g principal) (p₀)
    (P.principalInteriorIso_fac g principal) C.j (fourierIntegralLevelDiagram (k := k) P.phase) d
  exact (P.geometricOpenModels_agree op properCurveBaseChange C odd ι ψ d).2.some ≪≫
    (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e)

local notation "B" => U.unitChart
local notation "loc" => algebraMap (A) (B)
local notation "p₁" => Spec.algebraMap (B) (Localization.Away (loc (g₀)))

/-- On the unit chart the same affine localization computes the original
joint Artin–Schreier and Kummer compact module in each degree. -/
@[no_expose] def principalSignedCompactIso (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
    (C : TauCeti.Compactification (U.unitChartInterior.ι ≫ Spec.algebraMap Ω (B)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    letI := U.unitChart_nontrivial nz
    letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
    P.signCompactModule U nz odd ι ψ d ≅ (ModuleCat.extendScalars (specialize k ι ψ)).obj (limit
      (signedTower (k := k) (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz) ⋙
       arithmeticPullback (p₁) (ModuleCat.{0} (Λ)) ⋙
       fourierCompactModuleFunctor ((U.principalUnitInteriorIso g principal).hom ≫ C.j) (Λ) d)) := by
  letI := U.unitChart_nontrivial nz
  letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
  have op : IsOpen U.unitChartLocus := (U.unitChartLocus_eq_basicOpen_of_principal g principal) ▸
    (PrimeSpectrum.basicOpen (loc (g₀))).isOpen
  let e := compactLocalizationTower U.unitChartInterior (U.principalUnitInteriorIso g principal) (p₁)
    (U.principalUnitInteriorIso_fac g principal) C.j
    (signedTower (k := k) (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz)) d
  exact P.signCompactOpenModel U nz odd op C ι ψ d ≪≫
    (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e)

end DimensionGrowth.ConstructiblePhaseModel
