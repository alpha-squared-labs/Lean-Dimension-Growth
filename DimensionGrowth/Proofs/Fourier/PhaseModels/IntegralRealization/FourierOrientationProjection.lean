/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactPhaseTensor
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactPushforward
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierSpaceOrientation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionProjectionFormula
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedLeftUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineTopLisse
import all DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierSpaceOrientation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopDirectImageRankOne
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyFreeTensor

/-! Compact integration of an arbitrary pulled-back complex along relative
affine space, with its orientation over the original arithmetic base. -/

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

/-- For every bounded-below complex on the affine base, the compact integral
of its pullback is the derived tensor of the arithmetic orientation in degree
`2m` with the original complex. No local freeness assumption on the input is needed. -/
def vectorSpace_compactPullbackTensor (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (unit : IsUnit (Fintype.card k : Λ)) (m : ℕ) (j : CompactificationOf (Over.mk (p m)))
    (M : DerivedCategory.Plus (Sh (W))) :
    ((derivedLowerShriek.{0,0} (p m) j Λ).obj
      ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (p m)).obj M)).obj ≅
    ((T (W)).obj ((S (W) (2*(m:ℤ))).obj
      (orientationTwist k Λ A jl m (𝟙_ (Sh (W)))))).obj M.obj := by
  letI := Fintype.ofFinite Λ
  have : LocallyOfFiniteType (p m) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (p m) := quasiCompact_of_compactSpace (p m)
  let u := 𝟙_ (Sh (W))
  let I := etaleModuleInverseImage.{0,0} Λ (p m)
  let E := (DerivedCategory.Plus.singleFunctor _ 0).obj (I.obj u)
  let R := derivedLowerShriekUnbounded.{0,0} (p m) j Λ
  let K := (etaleModuleDerivedInverseImage.{0,0} Λ (p m)).obj M.obj
  let e := (S (V m) 0).mapIso ((Functor.Monoidal.εIso I).symm ≪≫ etaleModuleTensorUnitIso Λ (V m))
  let untensor := etaleDerivedTensorLeftUnitIso Λ (V m)
    ((etaleDerivedEquivalence.{0,0} Λ (V m)).functor.mapIso e ≪≫
      etaleDerivedEquivalenceSingleConstantIso Λ (V m))
  let proj := derivedLowerShriekUnboundedTensorMap.{0,0} Λ j E.obj M.obj
  have : IsIso proj := (isIso_derivedLowerShriekUnboundedTensorMap Λ (Fintype.card Λ)
    Fintype.card_pos (Nat.cast_card_eq_zero Λ) (p m)).2 j E.obj M.obj
  let top := (compactPushforwardComparison Λ (p m) j E).symm ≪≫
    DerivedCategory.Plus.ι.mapIso ((vectorSpace_orientation k Λ A jl unit m j u
      (isLocallyFreeEtaleModule_tensorUnit Λ (W))).some)
  exact compactPushforwardComparison Λ (p m) j _ ≪≫ R.mapIso (untensor.app K).symm ≪≫
    (asIso proj).symm ≪≫ ((T (W)).mapIso top).app M.obj

open Stacks.DerivedTensor.RingedSite in
/-- Tensoring with an exact coefficient sheaf in degree n gives the
degreewise exact tensor shifted by minus n. -/
def shiftedExactTensorIso (X : Scheme.{0}) (N : Sh X) (exactN : IsExactTensorRight Λ N) (n : ℤ)
    (M : DerivedCategory.Plus (Sh X)) :
    ((T X).obj ((DerivedCategory.singleFunctor (Sh X) n).obj N)).obj M.obj ≅
      (((etaleModuleDerivedTensorRight Λ N exactN).obj M).obj)⟦-n⟧ := by
  let E := etaleDerivedEquivalence.{0,0} Λ X
  let G := (derivedTensorProductFunctor (etaleRingedSite.{0,0} Λ X).O).flip.obj (E.functor.obj M.obj)
  let H := E.functor ⋙ G ⋙ E.inverse
  letI : G.CommShift ℤ := (canonicalDerivedTensorProduct (etaleRingedSite.{0,0} Λ X).O).commShift_left _
  have : H.CommShift ℤ := by
    change ((etaleModulesEquivalence.{0,0} Λ X).functor.mapDerivedCategory ⋙ G ⋙ (etaleModulesEquivalence.{0,0} Λ X).inverse.mapDerivedCategory).CommShift ℤ
    infer_instance
  let s := ((DerivedCategory.singleFunctors (Sh X)).shiftIso (-n) n 0 (by omega)).app N
  let a := H.mapIso s.symm ≪≫ (H.commShiftIso (-n)).app _
  exact a ≪≫ (shiftFunctor _ (-n)).mapIso ((etaleDerived_exactTensorIso Λ X N exactN).app M)

/-- The iterated arithmetic orientation preserves finite local freeness. -/
theorem orientationTwist_locallyFree (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (unit : IsUnit (Fintype.card k : Λ)) (m : ℕ) (N : Sh (W)) (free : IsLocallyFreeEtaleModule Λ N) :
    IsLocallyFreeEtaleModule Λ (orientationTwist k Λ A jl m N) := by
  induction m generalizing N with
  | zero => simpa only [orientationTwist] using free
  | succ m ih =>
    rw [orientationTwist]
    exact ih _ (isLocallyFreeEtaleModule_tensor Λ
      (isLocallyFreeEtaleModule_inverseImage Λ (Spec.algebraMap k A)
        (isLocallyFreeEtaleModule_homology_two_derivedLowerShriek_tensorUnit k Λ unit jl)) free)

/-- Compact integration of a pulled-back complex in D⁺ is the exact
orientation twist shifted by minus twice the relative dimension. -/
def vectorSpace_compactPullbackOrientation (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (unit : IsUnit (Fintype.card k : Λ)) (m : ℕ) (j : CompactificationOf (Over.mk (p m)))
    (M : DerivedCategory.Plus (Sh (W))) :
    let L := orientationTwist k Λ A jl m (𝟙_ (Sh (W)))
    let ex := isExactTensorRight_of_isLocallyFreeEtaleModule
      (orientationTwist_locallyFree k Λ A jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (W)))
    (derivedLowerShriek.{0,0} (p m) j Λ).obj ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (p m)).obj M) ≅
      ((etaleModuleDerivedTensorRight Λ L ex).obj M)⟦-(2*(m:ℤ))⟧ := by
  let L := orientationTwist k Λ A jl m (𝟙_ (Sh (W)))
  let ex := isExactTensorRight_of_isLocallyFreeEtaleModule
    (orientationTwist_locallyFree k Λ A jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (W)))
  let N := (etaleModuleDerivedTensorRight Λ L ex).obj M
  apply DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
  exact vectorSpace_compactPullbackTensor k Λ A jl unit m j M ≪≫
    shiftedExactTensorIso Λ (W) L ex (2*(m:ℤ)) M ≪≫
    (((DerivedCategory.Plus.ι (C := Sh (W))).commShiftIso (-(2*(m:ℤ)))).app N).symm

end DimensionGrowth.Fourier
