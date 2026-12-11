/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantSheafTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedSite

/-! Presenting the ordinary tensor of modules over the actual constant
ringed étale site by pointwise tensors before sheafification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ] (X : Scheme.{0})
local notation "R" => ULift.{1} Λ
local notation "J" => etaleSmallModelTopology.{0,0} X
local notation "O" => (etaleRingedSite.{0,0} Λ X).O
local notation "a" => Stacks.ConstantRingModules.constantRingedSiteRingMap (J) (R)
local notation "S" => presheafToSheaf (J) (ModuleCat.{1} (R))
local notation "E" => (etaleRingedModulesEquivalence.{0,0} Λ X).functor
local notation "T" => Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor (O))

private def commMap : (Functor.const (AsSmall.{1} X.Etale)ᵒᵖ).obj (CommRingCat.of (R)) ⟶ (O).obj where
  app U := CommRingCat.ofHom (((a).app U).hom)
  naturality _ _ f := by
    apply CommRingCat.hom_ext
    exact congrArg RingCat.Hom.hom ((a).naturality f)

/-- Sheafifying the two lifted coefficient presheaves and taking their
ringed tensor gives the sheafification of their pointwise tensor. -/
def ringed_tensorOnPresentations :
    ((S) ⋙ (E)).prod ((S) ⋙ (E)) ⋙ (T) ≅ tensor _ ⋙ (S) ⋙ (E) := by
  let a' := commMap Λ X
  have : Presheaf.IsLocallyInjective (J) (Sheaf.toRingCatMap.{1,1,1} (J) (Osharp := (O)) a') :=
    Stacks.ConstantRingModules.isLocallyInjective_constantRingedSiteRingMap (J) (R)
  have : Presheaf.IsLocallySurjective (J) (Sheaf.toRingCatMap.{1,1,1} (J) (Osharp := (O)) a') :=
    Stacks.ConstantRingModules.isLocallySurjective_constantRingedSiteRingMap (J) (R)
  exact constantRing_tensorOnPresentations.{1} (R) (J) (O) a'

end DimensionGrowth.Fourier
