/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticPerverseFourier
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFlatRestrictionReflection
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionLevelFlatness
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldEnlargementTransform
import Mathlib.CategoryTheory.CatCommSq
import Mathlib.CategoryTheory.Adjunction.Mates

/-! Changing the finite field of coefficients at a fixed positive precision.
Restriction detects the arithmetic middle heart, and the normalized Fourier
square also holds in the direction of extension of coefficients. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] (m : ℕ)
    {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)} [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F]
    (EF : E ≤ F) (odd : ringChar k ≠ 2) (n : ℕ)
local notation "A" K:arg => extensionIntegerLevel K n
local notation "t" K:arg => arithmeticExtensionPerverseTStructure k m K odd n
local notation "ρ" => extensionLevelInclusion EF n
local notation "U" => boundedConstructibleFiniteRingRestrict (ρ) k m

/-- A bounded constructible complex of the larger arithmetic coefficient
ring is perverse exactly when its restriction to the smaller ring is. -/
theorem extensionLevelInclusion_heart_iff (X : (vectorBoundedConstructible k m (A F)).FullSubcategory) :
    (t E).heart ((U).obj X) ↔ (t F).heart X := by
  have : NeZero (2 : k) := ⟨Ring.two_ne_zero odd⟩
  exact finiteMiddleSupport_flatRestrict_iff (ρ) k m
    ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1)
    (extensionIntegerLevel_arithmeticPerverseTruncations k m n E)
    (extensionIntegerLevel_arithmeticPerverseTruncations k m n F) X

/-- Restriction of scalars between the two arithmetic perverse hearts. -/
@[expose] def arithmeticHeartCoefficientRestriction : (t F).heart.FullSubcategory ⥤ (t E).heart.FullSubcategory :=
  (t E).heart.lift ((t F).heart.ι ⋙ (U)) (fun X ↦ (extensionLevelInclusion_heart_iff k m EF odd n X.obj).mpr X.property)

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (inc : characterCoefficientField ι ψ ≤ E)
    (B : BigEtaleSite.{0}) (j : CompactificationOf (Over.mk (fourierVectorBase k m))) (nt : ψ ≠ 1)
local notation "G" K:arg h:arg => boundedConstructibleVectorTransform k m (A K)
  (extensionIntegerCharacter ι ψ K h n) B (fourierOriginLift k) j

/-- The normalized integral naturally commutes with forward scalar extension
along the actual positive-precision map of the two coefficient fields. -/
def extensionLevelInclusion_extendFourierIso :
    let L := boundedConstructibleFlatExtend (ρ)
      ((RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1) k m
    (G E inc) ⋙ L ≅ L ⋙ (G F (inc.trans EF)) := by
  let flat := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat EF n)).1
  let adj := boundedConstructibleFlatAdjunction (ρ) flat k m
  have := extensionIntegerFourier_isEquivalence ι ψ E inc m B j odd nt n
  have := extensionIntegerFourier_isEquivalence ι ψ F (inc.trans EF) m B j odd nt n
  let e := (G E inc).asEquivalence
  let f := (G F (inc.trans EF)).asEquivalence
  let sq : CatCommSq (U) f.functor e.functor (U) :=
    ⟨extensionLevelInclusion_boundedTransform B m (fourierOriginLift k) j EF ι ψ inc n⟩
  let u := (CatCommSq.vInv _ f e _ sq).iso
  exact ((conjugateIsoEquiv (e.toAdjunction.comp adj) (adj.comp f.toAdjunction)).symm u).symm

/-- On the arithmetic perverse hearts the two Fourier equivalences commute
naturally with the restriction functor, on objects and morphisms. -/
def arithmeticHeartRestriction_fourierIso :
    let H := arithmeticHeartCoefficientRestriction k m EF odd n
    H ⋙ (arithmeticPerverseHeartFourier k m E odd n ι ψ inc B j nt).functor ≅
      (arithmeticPerverseHeartFourier k m F odd n ι ψ (inc.trans EF) B j nt).functor ⋙ H := by
  apply ((t E).heart.fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (t F).heart.ι
    (extensionLevelInclusion_boundedTransform B m (fourierOriginLift k) j EF ι ψ inc n)

end DimensionGrowth.Fourier
