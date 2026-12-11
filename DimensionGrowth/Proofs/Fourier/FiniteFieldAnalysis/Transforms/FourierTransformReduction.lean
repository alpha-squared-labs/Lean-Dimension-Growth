/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleRestrictScalarsDerived

/-! On bounded-below complexes at any lower precision, one normalized Fourier
transform commutes with restriction to a higher precision of the original
character order. The comparison is natural in the complex. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

variable {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
local notation "res" X => etaleModuleRestrictScalars ρ X
local notation "Dres" X => (etaleModuleRestrictScalars ρ X).mapDerivedCategoryPlus
local instance transformReductionSheafify (A : Type) [CommRing A] (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} A) := hasSheafifyEtale X A

private def tensorSquare {X : Scheme.{0}} (L : EtaleModules.{0,0} R X) (N : EtaleModules.{0,0} S X)
    (e : (etaleModuleExtendScalars ρ X).obj L ≅ N) :
    (res X) ⋙ tensorRight L ≅ tensorRight N ⋙ (res X) := by
  let P := etaleScalarProjection ρ X
  let K := (etaleModuleExtendScalars ρ X).obj L
  let c : tensorRight K ⋙ (res X) ≅ (res X) ⋙ tensorRight L := NatIso.ofComponents
    (fun M ↦ P.app (M,L)) fun {M M'} f ↦ by
      have h := P.hom.naturality ((f, 𝟙 L) : (M,L) ⟶ (M',L))
      change (res X).map (f ⊗ₘ (etaleModuleExtendScalars ρ X).map (𝟙 L)) ≫ _ =
        _ ≫ ((res X).map f ⊗ₘ 𝟙 L) at h
      change (res X).map (f ▷ (etaleModuleExtendScalars ρ X).obj L) ≫ P.hom.app (M',L) =
        P.hom.app (M,L) ≫ (res X).map f ▷ L
      simpa only [CategoryTheory.Functor.map_id,tensorHom_id] using h
  exact c.symm ≪≫ Functor.isoWhiskerRight ((tensoringRight _).mapIso e) _

private def inverseImageSquare {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Dres Y) ⋙ etaleModuleDerivedInverseImagePlus.{0,0} R f ≅
      etaleModuleDerivedInverseImagePlus.{0,0} S f ⋙ (Dres X) :=
  mapDerivedCategoryPlusCompIso _ _ ≪≫ mapDerivedCategoryPlusNatIso (etaleModuleInverseImageRestrictScalars ρ f) ≪≫
    (mapDerivedCategoryPlusCompIso _ _).symm

private def derivedTensorSquare {X : Scheme.{0}} (L : EtaleModules.{0,0} R X) (N : EtaleModules.{0,0} S X)
    (h : IsExactTensorRight R L) (h' : IsExactTensorRight S N)
    (e : (etaleModuleExtendScalars ρ X).obj L ≅ N) :
    (Dres X) ⋙ etaleModuleDerivedTensorRight R L h ≅
      etaleModuleDerivedTensorRight S N h' ⋙ (Dres X) := by
  have := h.1
  have := h.2.1
  have := h.2.2
  have := h'.1
  have := h'.2.1
  have := h'.2.2
  exact mapDerivedCategoryPlusCompIso _ _ ≪≫ mapDerivedCategoryPlusNatIso (tensorSquare ρ L N e) ≪≫
    (mapDerivedCategoryPlusCompIso _ _).symm

/-- Compact pushforward commutes with derived restriction of scalars on D⁺
for the actual compactification used in the integral. -/
def lowerShriekPlusRestrictScalars {X Y : Scheme.{0}} (f : X ⟶ Y)
    (j : CompactificationOf (Over.mk f)) :
    (Dres X) ⋙ derivedLowerShriek.{0,0} f j R ≅ derivedLowerShriek.{0,0} f j S ⋙ (Dres Y) := by
  let JR := etaleModuleExtensionByZero.{0,0} R j.immersion
  let JS := etaleModuleExtensionByZero.{0,0} S j.immersion
  let e : (Dres X) ⋙ JR.rightDerivedFunctorPlus ≅ JS.rightDerivedFunctorPlus ⋙ (Dres _) :=
    Functor.isoWhiskerLeft _ (exactMapDerivedCategoryPlusIso JR).symm ≪≫
    mapDerivedCategoryPlusCompIso _ _ ≪≫ mapDerivedCategoryPlusNatIso (etaleModuleExtensionByZeroRestrictScalars ρ j.immersion) ≪≫
    (mapDerivedCategoryPlusCompIso _ _).symm ≪≫ Functor.isoWhiskerRight (exactMapDerivedCategoryPlusIso JS) _
  exact Functor.isoWhiskerRight e _ ≪≫ Functor.isoWhiskerLeft _ (etaleModuleDerivedDirectImageRestrictScalars ρ j.toBase).symm

open EllipticArtinSchreier BettiPhaseGraph
variable (B : BigEtaleSite.{0}) {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ (n+1)

/-- In every dimension, and for every pair of positive precisions, applying
the normalized transform before or after restriction of scalars gives naturally
isomorphic functors on the full bounded-below derived category. -/
def originalOrderVectorTransformRestrict (m : ℕ) {r t : ℕ} (le : r ≤ t)
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m))) :
    (etaleModuleRestrictScalars (originalOrderReduce ι ψ le) _).mapDerivedCategoryPlus ⋙
        normalizedVectorTransform k m (Rₙ t) (originalOrderCharacter ι ψ t) B o j ≅
      normalizedVectorTransform k m (Rₙ r) (originalOrderCharacter ι ψ r) B o j ⋙
        (etaleModuleRestrictScalars (originalOrderReduce ι ψ le) _).mapDerivedCategoryPlus := by
  let φ := originalOrderReduce ι ψ le
  let D := (etaleModuleRestrictScalars φ (Spec (.of (MvPolynomial (Fin m) k)))).mapDerivedCategoryPlus
  let p := fourierVectorBase k m
  let fst := pullback.fst p p
  let snd := pullback.snd p p
  let jc := j.baseChange (IsPullback.of_hasPullback p p)
  let L (a : ℕ) := fourierVectorKernel k m (Rₙ a) (originalOrderCharacter ι ψ a) B o
  let h (a : ℕ) := fourierVectorKernel_exact k m (Rₙ a) (originalOrderCharacter ι ψ a) B o
  let d₁ := inverseImageSquare φ fst
  let d₂ := derivedTensorSquare φ (L t) (L r) (h t) (h r) (originalOrderVectorKernelExtend B ι ψ m le o)
  let d₃ := lowerShriekPlusRestrictScalars φ snd jc
  let core : D ⋙ fourierVectorIntegral k m (Rₙ t) (originalOrderCharacter ι ψ t) B o j ≅
      fourierVectorIntegral k m (Rₙ r) (originalOrderCharacter ι ψ r) B o j ⋙ D :=
    (Functor.isoWhiskerRight d₁ (etaleModuleDerivedTensorRight (Rₙ t) (L t) (h t) ⋙
      derivedLowerShriek.{0,0} snd jc (Rₙ t))) ≪≫
    Functor.isoWhiskerLeft (etaleModuleDerivedInverseImagePlus.{0,0} (Rₙ r) fst)
      (Functor.isoWhiskerRight d₂ (derivedLowerShriek.{0,0} snd jc (Rₙ t)) ≪≫
        Functor.isoWhiskerLeft (etaleModuleDerivedTensorRight (Rₙ r) (L r) (h r)) d₃)
  exact Functor.isoWhiskerRight core _ ≪≫ Functor.isoWhiskerLeft _ (D.commShiftIso (m:ℤ)).symm

end DimensionGrowth.Fourier
