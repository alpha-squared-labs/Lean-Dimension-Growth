/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteCoefficientRestriction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierCharacterScalarExtension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientFieldEnlargement
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierTransformReduction

/-! The arithmetic vector pairing kernel and the normalized Fourier–Deligne
transform under change of a finite coefficient ring, in particular between
two finite coefficient fields at the same integral precision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] padicIntAlgebraOfRat HasDerivedCategory.standard Sheaf.monoidalCategory
  isMonoidal_W_etaleModules etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable (B : BigEtaleSite.{0}) {k : Type} [Field k] [Fintype k] {R S : Type}
    [CommRing R] [CommRing S] [Finite R] [Finite S] (ρ : R →+* S)
    (χ : AddChar k R) (τ : AddChar k S) (comp : ∀ a, ρ (χ a) = τ a) (m : ℕ)
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))

/-- Extending the coefficients of the actual arithmetic vector pairing
kernel gives the kernel for the extended additive character. -/
def vectorKernelExtendScalars :
    (etaleModuleExtendScalars ρ _).obj (fourierVectorKernel k m R χ B o) ≅
      fourierVectorKernel k m S τ B o := by
  let A := specObject (Polynomial k) B (schemeSizeBelow_spec_polynomial k B)
  let x := Stacks.EtaleCohomology.affineLineOrigin k
  let μ := artinSchreierCharacter k (Polynomial k) Polynomial.X χ x o
  let ν := artinSchreierCharacter k (Polynomial k) Polynomial.X τ x o
  let e := characterLineExtendScalars ρ B A x μ ν
    (isOpen_ker_artinSchreierCharacter k _ _ _ _ x o)
    (isOpen_ker_artinSchreierCharacter k _ _ _ _ x o)
    (fun g ↦ by exact comp _)
  let f := fourierVectorPairing k m
  let a := (etaleModuleInverseImageAdj.{0,0} R f).comp (etaleModuleExtendScalarsAdj ρ _)
  let b := (etaleModuleExtendScalarsAdj ρ _).comp (etaleModuleInverseImageAdj.{0,0} S f)
  exact (a.leftAdjointUniq (b.ofNatIsoRight (etaleModuleDirectImageRestrictScalars ρ f))).app _ ≪≫
    (etaleModuleInverseImage.{0,0} S f).mapIso e

/-- Restriction of scalars commutes naturally with the normalized vector
Fourier transform on the full bounded-below category whenever ρ carries
the first additive character to the second. -/
def normalizedVectorTransformRestrictScalars :
    (etaleModuleRestrictScalars ρ _).mapDerivedCategoryPlus ⋙ normalizedVectorTransform k m R χ B o j ≅
      normalizedVectorTransform k m S τ B o j ⋙ (etaleModuleRestrictScalars ρ _).mapDerivedCategoryPlus := by
  let D := (etaleModuleRestrictScalars ρ (Spec (.of (MvPolynomial (Fin m) k)))).mapDerivedCategoryPlus
  let p := fourierVectorBase k m
  let fst := pullback.fst p p
  let snd := pullback.snd p p
  let jc := j.baseChange (IsPullback.of_hasPullback p p)
  let LR := fourierVectorKernel k m R χ B o
  let LS := fourierVectorKernel k m S τ B o
  let hR := fourierVectorKernel_exact k m R χ B o
  let hS := fourierVectorKernel_exact k m S τ B o
  let d₁ := inverseImageSquare ρ fst
  let d₂ := derivedTensorSquare ρ LR LS hR hS (vectorKernelExtendScalars B ρ χ τ comp m o)
  let d₃ := lowerShriekPlusRestrictScalars ρ snd jc
  let core : D ⋙ fourierVectorIntegral k m R χ B o j ≅ fourierVectorIntegral k m S τ B o j ⋙ D :=
    Functor.isoWhiskerRight d₁ (etaleModuleDerivedTensorRight R LR hR ⋙ derivedLowerShriek.{0,0} snd jc R) ≪≫
    Functor.isoWhiskerLeft (etaleModuleDerivedInverseImagePlus.{0,0} S fst)
      (Functor.isoWhiskerRight d₂ (derivedLowerShriek.{0,0} snd jc R) ≪≫
        Functor.isoWhiskerLeft (etaleModuleDerivedTensorRight S LS hS) d₃)
  exact Functor.isoWhiskerRight core _ ≪≫ Functor.isoWhiskerLeft _ (D.commShiftIso (m:ℤ)).symm

/-- The transform comparison restricts to the actual bounded constructible
categories for every map of finite coefficient rings. -/
def boundedVectorTransformRestrictScalars :
    let G := boundedConstructibleFiniteRingRestrict ρ k m
    G ⋙ boundedConstructibleVectorTransform k m R χ B o j ≅
      boundedConstructibleVectorTransform k m S τ B o j ⋙ G := by
  apply ((vectorBoundedConstructible k m R).fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (vectorBoundedConstructible k m S).ι
    (normalizedVectorTransformRestrictScalars B ρ χ τ comp m o j)

variable {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} (EF : E ≤ F)
  [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (inc : characterCoefficientField ι ψ ≤ E)
local notation "C" K:arg n:arg => extensionIntegerLevel K n
local notation "α" K:arg incl:arg n:arg => extensionIntegerCharacter ι ψ K incl n

/-- At a common positive precision, enlarging the integer coefficient
field carries the original pairing kernel to the larger field's kernel. -/
def extensionLevelInclusion_vectorKernel (n : ℕ) :
    (etaleModuleExtendScalars (extensionLevelInclusion EF n) _).obj
      (fourierVectorKernel k m (C E n) (α E inc n) B o) ≅
      fourierVectorKernel k m (C F n) (α F (inc.trans EF) n) B o :=
  vectorKernelExtendScalars B _ _ _ (extensionLevelInclusion_character EF ι ψ inc n) m o

/-- The full normalized transform commutes with restriction from the larger
coefficient field's integers to the smaller field's integers at that precision. -/
def extensionLevelInclusion_normalizedTransform (n : ℕ) :
    (etaleModuleRestrictScalars (extensionLevelInclusion EF n) _).mapDerivedCategoryPlus ⋙
      normalizedVectorTransform k m (C E n) (α E inc n) B o j ≅
    normalizedVectorTransform k m (C F n) (α F (inc.trans EF) n) B o j ⋙
      (etaleModuleRestrictScalars (extensionLevelInclusion EF n) _).mapDerivedCategoryPlus :=
  normalizedVectorTransformRestrictScalars B _ _ _ (extensionLevelInclusion_character EF ι ψ inc n) m o j

/-- At the same precision over nested coefficient fields, the two Fourier
functors commute with restriction on bounded constructible objects and morphisms. -/
def extensionLevelInclusion_boundedTransform (n : ℕ) :
    let G := boundedConstructibleFiniteRingRestrict (extensionLevelInclusion EF n) k m
    G ⋙ boundedConstructibleVectorTransform k m (C E n) (α E inc n) B o j ≅
      boundedConstructibleVectorTransform k m (C F n) (α F (inc.trans EF) n) B o j ⋙ G :=
  boundedVectorTransformRestrictScalars B _ _ _ (extensionLevelInclusion_character EF ι ψ inc n) m o j

/-- At a common precision, Fourier output has the same perverse upper
support bound after restricting its coefficients to the smaller field. -/
theorem extensionLevelInclusion_transformUpper_iff (n : ℕ)
    (Y : (vectorBoundedConstructible k m (C F n)).FullSubcategory) (t : ℤ) :
    let G := boundedConstructibleFiniteRingRestrict (extensionLevelInclusion EF n) k m
    vectorUpperCondition k m (C E n) t ((boundedConstructibleVectorTransform k m (C E n) (α E inc n) B o j).obj (G.obj Y)) ↔
      vectorUpperCondition k m (C F n) t ((boundedConstructibleVectorTransform k m (C F n) (α F (inc.trans EF) n) B o j).obj Y) := by
  let cmp := (extensionLevelInclusion_boundedTransform B m o j EF ι ψ inc n).app Y
  let P := vectorUpperCondition k m (C E n) t
  exact (Iff.intro (P.prop_of_iso cmp) (P.prop_of_iso cmp.symm)).trans
    (vectorUpperCondition_finiteRingRestrict_iff (extensionLevelInclusion EF n) k m _ t)

end DimensionGrowth.Fourier
