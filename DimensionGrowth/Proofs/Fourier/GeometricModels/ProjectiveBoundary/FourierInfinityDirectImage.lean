/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckStalk
public import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree

/-! The cohomology sheaf and ordinary stalk on the reciprocal chart, with
the actual inverse image and derived direct image of module sheaves. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y U V : Scheme.{0}} (Λ : Type) [CommRing Λ]
    (j : U ⟶ Y) (b : X ⟶ Y) (i : V ⟶ X) (v : V ⟶ U) (w : v ≫ j = i ≫ b)
    (K : DerivedCategory (EtaleModules.{0,0} Λ U)) (n : ℤ)
local notation "H" X:arg => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ X) n
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "low" => (H Y).obj ((pf j).obj K)
local notation "high" => (H X).obj ((pf i).obj ((pb v).obj K))
local notation "bc" => (etaleModuleDerivedBaseChangeGeneral.{0,0} Λ j b v i w).app K

/-- Cohomology of a Cartesian ordinary direct image for which the
canonical base change arrow is invertible. The hypothesis on the arrow
holds on the reciprocal chart by `infinityFiniteChart_generalBaseChange`. -/
@[expose] def baseChangeDirectImageCohomologyIso (hinv : IsIso (bc)) : (arithmeticPullback b (ModuleCat.{1} Λ)).obj (low) ≅ (high) := by
  let iso := (etaleModuleInverseImage.{0,0} Λ b).mapDerivedCategoryHomologyFunctorIso n
  exact (iso.app ((pf j).obj K)).symm ≪≫ (H X).mapIso (asIso (bc))

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
/-- The upstairs ordinary direct-image stalk is the stalk downstairs
at the projected geometric point, in the module universe of the phase. -/
def baseChangeDirectImageStalkIso (hinv : IsIso (bc)) :
    (Scheme.pointSmallEtale s).sheafFiber.obj (high) ≅ (Scheme.pointSmallEtale (s ≫ b)).sheafFiber.obj (low) :=
  (Scheme.pointSmallEtale s).sheafFiber.mapIso
      (baseChangeDirectImageCohomologyIso Λ j b i v w K n hinv).symm ≪≫
    (arithmeticPointStalkIso (A := ModuleCat.{1} Λ) s b (s ≫ b) rfl).app (low)

/-- Geometric transport acts trivially on the downstairs cohomology
sheaf pulled back to a point fixed by the deck transformation. -/
theorem baseChangeDirectImage_fixedStalk (d : X ≅ X) (fixed : s ≫ d.hom = 𝟙 _ ≫ s) (hd : d.hom ≫ b = b) :
    descendedDeckStalk d s (𝟙 _) fixed b hd (low) = 𝟙 _ :=
  fixedDeckPullbackStalk d s fixed b hd (low)

end DimensionGrowth.Fourier
