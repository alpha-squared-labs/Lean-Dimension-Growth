/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactProjectionFunctor
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactPushforwardFunctor
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierShiftedTensorFunctor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedLeftUnit

/-! The arithmetic compact orientation as an isomorphism of functors on the parameter category. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  etaleModuleInverseImageSheafPullbackMonoidal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
attribute [local instance] RingedSite.hasSheafCompose_forget₂_ringCat additive_etaleModulesEquivalence
  Stacks.SheafOfModules.Tensor.sheafTensorObjAdditiveLocal
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ

variable (k Λ A : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ] [CommRing A] [Algebra k A]
local notation "W" => Spec (.of A)
local notation "V" m => Spec (.of (MvPolynomial (Fin m) A))
local notation "p" m => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "Sh" X => EtaleModules.{0,0} Λ X
local notation "S" X:arg n:arg => DerivedCategory.singleFunctor (Sh X) n
local notation "T" X => etaleDerivedTensor.{0,0} Λ X

/-- The compact affine-space integral equals the shifted arithmetic orientation
twist as a natural isomorphism in every bounded-below parameter complex. -/
def vectorSpace_compactOrientationFunctor (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (unit : IsUnit (Fintype.card k : Λ)) (m : ℕ) (j : CompactificationOf (Over.mk (p m))) :
    let L := orientationTwist k Λ A jl m (𝟙_ (Sh (W)))
    let ex := isExactTensorRight_of_isLocallyFreeEtaleModule
      (orientationTwist_locallyFree k Λ A jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (W)))
    etaleModuleDerivedInverseImagePlus.{0,0} Λ (p m) ⋙ derivedLowerShriek.{0,0} (p m) j Λ ≅
      etaleModuleDerivedTensorRight Λ L ex ⋙ shiftFunctor _ (-(2*(m:ℤ))) := by
  let u := 𝟙_ (Sh (W))
  let L := orientationTwist k Λ A jl m u
  let ex := isExactTensorRight_of_isLocallyFreeEtaleModule
    (orientationTwist_locallyFree k Λ A jl unit m u (isLocallyFreeEtaleModule_tensorUnit Λ (W)))
  let I := etaleModuleInverseImage.{0,0} Λ (p m)
  let D := etaleModuleDerivedInverseImagePlus.{0,0} Λ (p m)
  let U := etaleModuleDerivedInverseImage.{0,0} Λ (p m)
  let E := (DerivedCategory.Plus.singleFunctor _ 0).obj (I.obj u)
  let R := derivedLowerShriekUnbounded.{0,0} (p m) j Λ
  let e := (S (V m) 0).mapIso ((Functor.Monoidal.εIso I).symm ≪≫ etaleModuleTensorUnitIso Λ (V m))
  let untensor := etaleDerivedTensorLeftUnitIso Λ (V m)
    ((etaleDerivedEquivalence.{0,0} Λ (V m)).functor.mapIso e ≪≫ etaleDerivedEquivalenceSingleConstantIso Λ (V m))
  let top := (compactPushforwardComparison Λ (p m) j E).symm ≪≫
    DerivedCategory.Plus.ι.mapIso ((vectorSpace_orientation k Λ A jl unit m j u
      (isLocallyFreeEtaleModule_tensorUnit Λ (W))).some)
  let proj := compactProjectionFunctor Λ (p m) j E.obj
  let diag := etaleModuleDerivedTensorRight Λ L ex
  apply (DerivedCategory.TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft D (compactPushforwardComparisonFunctor Λ (p m) j) ≪≫
    Functor.isoWhiskerLeft DerivedCategory.Plus.ι
      (Functor.isoWhiskerLeft U (Functor.isoWhiskerRight untensor.symm R) ≪≫ proj.symm ≪≫ (T (W)).mapIso top) ≪≫
    shiftedExactTensorFunctor Λ (W) L ex (2*(m:ℤ)) ≪≫
    Functor.isoWhiskerLeft diag ((DerivedCategory.Plus.ι (C := Sh (W))).commShiftIso (-(2*(m:ℤ)))).symm

end DimensionGrowth.Fourier
