/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckProjectionInput
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckTensorProjection
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckProjectionInput
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckTensorProjection

/-! Tensor descent when both factors come from the base of a deck square. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped CategoryTheory.Prod
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
  RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{0}} (π : X ⟶ Y) (d : X ≅ X) (hd : d.hom ≫ π = π)
local notation "P" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "T" S:arg => Functor.uncurry.obj (etaleDerivedTensor.{0,0} Λ S)
local notation "μ" f:arg => etaleDerivedInverseImageTensorIso.{0,0} Λ f
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "w" => hd.trans (Category.comp_id π).symm
local notation "σ" => etaleModuleDerivedInverseImageSquareIso Λ π (𝟙 Y) π d.hom (w)
local notation "ι" => deckDerivedId Λ Y
local notation "inp" K:arg => deckProjectionInputDescent Λ π d.hom hd K

/-- On two pulled-back inputs the actual upstairs tensorator identifies descent
with descent on their tensor, followed by pullback of one base automorphism
independent of the deck transformation. -/
theorem phaseDeckTensor_twoInputs (A K : DerivedCategory (sh Y)) :
    (P d.hom).map ((μ π).hom.app (A,K)) ≫
        deckProjectionTensorDescent Λ π d hd ((P π).obj A) K (inp A) =
      inp ((T Y).obj (A,K)) ≫ (P π).map (deckProjectionBaseIso Λ A K).hom ≫ (μ π).hom.app (A,K) := by
  let M := (T Y).obj (A,K)
  have square := phaseTensorPullback_square Λ π (𝟙 Y) π d.hom (w) A K
  unfold Stacks.AffineProjectionFormula.TensorComparisonCompatible at square
  simp only [Stacks.AffineProjectionFormula.squareCompositeIso_hom_app,Iso.refl_inv,NatTrans.id_app,
    Category.comp_id] at square
  let σA := (σ).app A
  let σK := (σ).app K
  let σM := (σ).app M
  let p := (P π).map ((ι).hom.app A)
  let q := (P π).map ((ι).hom.app K)
  have pair : (σA.hom ×ₘ σK.hom) ≫ ((σA.inv ≫ p) ×ₘ (σK.inv ≫ q)) = p ×ₘ q := by ext <;> simp
  have nat := (μ π).hom.naturality ((ι).hom.app A ×ₘ (ι).hom.app K)
  change (P π).map ((T Y).map _) ≫ (μ π).hom.app (A,K) =
    (μ π).hom.app (_,_) ≫ (T X).map (p ×ₘ q) at nat
  have base : (ι).hom.app M ≫ (deckProjectionBaseIso Λ A K).hom =
      (μ (𝟙 Y)).hom.app (A,K) ≫ (T Y).map ((ι).hom.app A ×ₘ (ι).hom.app K) := by
    change (ι).hom.app M ≫ (ι).inv.app M ≫ _ = _
    rw [Iso.hom_inv_id_app_assoc]
    rfl
  apply (cancel_epi σM.hom).mp
  change σM.hom ≫ (P d.hom).map ((μ π).hom.app (A,K)) ≫ (μ d.hom).hom.app (_,_) ≫
      (T X).map ((σA.inv ≫ p) ×ₘ (σK.inv ≫ q)) =
    σM.hom ≫ (σM.inv ≫ (P π).map ((ι).hom.app M)) ≫ _ ≫ _
  simp only [Category.assoc,Iso.hom_inv_id_assoc]
  change _ = (P π).map ((ι).hom.app M) ≫ (P π).map (deckProjectionBaseIso Λ A K).hom ≫ _
  rw [← Category.assoc ((P π).map _),← (P π).map_comp,base,(P π).map_comp,Category.assoc,nat]
  have sq : (P π).map ((μ (𝟙 Y)).hom.app (A,K)) ≫ (μ π).hom.app (_,_) ≫ (T X).map (σA.hom ×ₘ σK.hom) =
      σM.hom ≫ (P d.hom).map ((μ π).hom.app (A,K)) ≫ (μ d.hom).hom.app (_,_) := square
  simpa only [Category.assoc,← (T X).map_comp,pair] using
    congrArg (· ≫ (T X).map ((σA.inv ≫ p) ×ₘ (σK.inv ≫ q))) sq.symm
end DimensionGrowth.Fourier
