/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionCompactFubini
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionUniversalCoefficients
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleOpenCompact
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphWeightedTower

/-! Ranks of sections of a signed lower shriek on a locally closed phase graph. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections ConstructiblePhaseModel
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (et : Algebra.Etale A (Cover u))
local notation "O" => ↥(characterOrder ι ψ)
local notation "Λ" => Integral k
local notation "T₀" => signedPrecisionDiagram ι ψ u et r
local notation "X₀" => Spec (.of A)
local notation "single" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
variable {W Y : Scheme.{0}} (π : Spec (.of A) ⟶ Y) (j : CompactificationOf (Over.mk π)) (g : W ⟶ Y)
    {K : Type} [Field K] (v : W ⟶ Spec (.of K)) (jw : CompactificationOf (Over.mk v))

/-- Compact hypercohomology of the parameter section of the derived signed Fourier direct image. -/
@[no_expose] def signedDirectImageSectionRank {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (et : Algebra.Etale A (Cover u))
    {W Y : Scheme.{0}} (π : Spec (.of A) ⟶ Y) (j : CompactificationOf (Over.mk π)) (g : W ⟶ Y)
    {K : Type} [Field K] (v : W ⟶ Spec (.of K)) (jw : CompactificationOf (Over.mk v)) (i : ℤ) : ℕ :=
  Module.finrank ↥(characterCoefficientField ι ψ) ((ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)).obj
    (limit (((((signedPrecisionDiagram ι ψ u et r) ⋙ (single) ⋙ derivedLowerShriek.{0,0} π j ↥(characterOrder ι ψ)) ⋙
      etaleModuleDerivedInverseImagePlus.{0,0} ↥(characterOrder ι ψ) g)) ⋙
      compactlySupportedCohomologyGroup.{0,0} K v jw ↥(characterOrder ι ψ) i)))

variable {V : Scheme.{0}} {q : V ⟶ W} [CompactSpace V] [QuasiSeparatedSpace V] [CompactSpace W] [QuasiSeparatedSpace W]
    [IsSeparated q] [LocallyOfFiniteType q] [IsSeparated v] [LocallyOfFiniteType v]

/-- The section of `Rπ!` computes the original signed tower on its scheme-theoretic fibre product. -/
theorem signedDirectImageSectionRank_eq_compactTowerRank [IsSepClosed K] {t : V ⟶ (X₀)} (sq : IsPullback t q π g)
    (C : TauCeti.Compactification (q ≫ v)) (odd : ringChar k≠2) (i : ℕ) :
    signedDirectImageSectionRank ι ψ r u et π j g v jw i = compactTowerRank C.j
      (signedTower (k:=k) r u et ⋙ arithmeticPullback t (ModuleCat.{0} (Λ))) ι ψ i :=
  (signedSection_directImageRank v jw (EndpointOrthogonality.stacksCompactification C) ι ψ u et r j sq i).trans
    (pulledSignedOrderRank_eq_compactTowerRank ι ψ r u et t (q ≫ v) C odd i)

variable {n : ℕ} {S : Set (Vec (Alg k) n)} {h f : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k:=k) S f) (U : ConstructiblePhaseModel (k:=k) S h)
    (nz : ∀ x ∈ S, h x ≠ 0) (odd : ringChar k≠2) (openLocus : IsOpen M.locus)
local notation "Ω" => Alg k
local notation "B" => U.unitChart
local notation "loc" => algebraMap (fourierComponentRing S) (B)
local notation "e" => interiorToUnitInteriorIso M U nz
local notation "t₁" => (e).hom ≫ U.unitChartInterior.ι
local notation "raw" => signedTower (k:=k) r u et

include openLocus in
/-- For a cartesian locally closed section with the prescribed pullback of the
phase and Kummer unit, the hypercohomology gives the project's signed compact
module of that section, including all dyadic coefficient transitions. -/
theorem signedDirectImageSectionRank_eq_signCompactModule
    (a : A →+* (B)) (base : ∀ c,a (algebraMap k A c)=algebraMap Ω (B) (algebraMap k Ω c))
    (hr : a r=loc M.phase) (hu : a u=loc U.phase)
    (w : W ⟶ Spec (.of Ω)) (J : CompactificationOf (Over.mk w)) (b : M.interiorOpen.toScheme ⟶ W)
    (sq : IsPullback ((t₁) ≫ Spec.map (CommRingCat.ofHom a)) b π g)
    (geom : (e).hom ≫ U.unitChartInterior.ι ≫ Spec.algebraMap Ω (B) = b ≫ w)
    [CompactSpace M.interiorOpen.toScheme] [QuasiSeparatedSpace M.interiorOpen.toScheme]
    [IsSeparated b] [LocallyOfFiniteType b] [IsSeparated w] [LocallyOfFiniteType w] (i : ℕ) :
    signedDirectImageSectionRank ι ψ r u et π j g w J i = Module.finrank Coeff (M.signCompactModule U nz odd ι ψ i) := by
  let := U.unitChart_nontrivial nz
  let := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
  let : Algebra.FiniteType Ω (B) := Algebra.FiniteType.trans (S:=fourierComponentRing S) inferInstance inferInstance
  have : LocallyOfFiniteType (Spec.algebraMap Ω (B)) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  let : IsNoetherian (Spec (.of (B))) := { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap Ω (B)) }
  let C₀ := U.unitCompactification odd
  let C := TauCeti.Compactification.ofHom (U.unitChartInterior.ι ≫ C₀.j) C₀.p (by rw [Category.assoc,C₀.obj.ι_π])
  let C' := C.precomp (e).hom geom
  let et' := U.unitChartEtale odd nz
  let a₀ := Spec.map (CommRingCat.ofHom a)
  let D := signedTower (k:=k) (loc M.phase) (loc U.phase) et'
  let F := arithmeticPullback (t₁) (ModuleCat.{0} (Λ))
  let cmp := signedTower_baseChange (k:=k) a base r u (loc M.phase) (loc U.phase) hr hu et et'
  let tower : (raw) ⋙ arithmeticPullback ((t₁) ≫ a₀) (ModuleCat.{0} (Λ)) ≅ D ⋙ F :=
    Functor.isoWhiskerLeft (raw) (arithmeticPullbackComp (ModuleCat.{0} (Λ)) (t₁) a₀) ≪≫ Functor.isoWhiskerRight cmp F
  exact (signedDirectImageSectionRank_eq_compactTowerRank ι ψ r u et π j g w J sq C' odd i).trans
    ((compactTowerRank_congr C'.j tower ι ψ i).trans (M.locallyClosedSignedCompactIso U nz odd openLocus C ι ψ i).toLinearEquiv.finrank_eq.symm)

end DimensionGrowth.Fourier
