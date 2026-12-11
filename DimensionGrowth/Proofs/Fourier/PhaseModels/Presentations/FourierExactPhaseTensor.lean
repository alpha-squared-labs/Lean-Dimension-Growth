/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRingedPhaseFlat
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.FlatSingleTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.Basic

/-! Global comparison between the two Fourier tensor models. The coefficient
sheaf can be any sheaf whose right tensor is exact. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Stacks.EtaleCohomology Stacks.DerivedTensor.RingedSite
open scoped MonoidalCategory
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  RingedSite.hasSheafCompose_forget₂_ringCat additive_etaleModulesEquivalence
  Stacks.SheafOfModules.Tensor.sheafTensorObjAdditiveLocal
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] (X : Scheme.{0}) (N : EtaleModules.{0,0} Λ X)
local notation "O₀" => (etaleRingedSite.{0,0} Λ X).O
local notation "F" => (etaleModulesEquivalence.{0,0} Λ X).functor
local notation "E" => etaleDerivedEquivalence.{0,0} Λ X
local notation "M₀" => (F).obj N
local notation "G" => (Stacks.SheafOfModules.Tensor.sheafTensor (O₀)).obj (M₀)
local notation "S" => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ X) 0

/-- Over the original étale site, tensor by a flat coefficient sheaf in the
ringed derived category equals the degreewise exact Fourier tensor. -/
def etaleDerived_exactTensorIso (exactN : IsExactTensorRight Λ N) :
    DerivedCategory.Plus.ι ⋙ (etaleDerivedTensor.{0,0} Λ X).obj ((S).obj N) ≅
      etaleModuleDerivedTensorRight Λ N exactN ⋙ DerivedCategory.Plus.ι := by
  have := exactN.1
  have := exactN.2.1
  have := exactN.2.2
  let h := etaleModules_flatOfExact Λ X N exactN
  have := DerivedTensorProduct.preservesFiniteLimits_sheafTensorObj (O₀) (M₀) h
  have := DerivedTensorProduct.preservesFiniteColimits_sheafTensorObj (O₀) (M₀) h
  let L := tensorRight N
  let c := Dualizing.mapDerivedCategoryCompNatIso (F) (G) (L ⋙ (F)) (etaleModules_tensorLeftComparison Λ X N) ≪≫
    (Dualizing.mapDerivedCategoryCompNatIso L (F) (L ⋙ (F)) (Iso.refl _)).symm
  let single := ((F).mapDerivedCategorySingleFunctor 0).app N ≪≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).app (M₀)
  let t := (derivedTensorProductFunctor (O₀)).mapIso single ≪≫
    DerivedTensorProduct.flatSingleTensorIso (O₀) (canonicalDerivedTensorProduct (O₀)) (M₀) h
  let cmp : (etaleDerivedTensor.{0,0} Λ X).obj ((S).obj N) ≅ L.mapDerivedCategory :=
    Functor.isoWhiskerLeft (E).functor (Functor.isoWhiskerRight t (E).inverse) ≪≫
    Functor.isoWhiskerRight c (E).inverse ≪≫
    Functor.isoWhiskerLeft L.mapDerivedCategory (E).unitIso.symm ≪≫ Functor.rightUnitor _
  exact Functor.isoWhiskerLeft DerivedCategory.Plus.ι cmp

end DimensionGrowth.Fourier
