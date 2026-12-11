/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricSquareDescent
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteSquareMates
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleBaseChangeUnboundedMate

/-! The projection formula uses the geometric base-change morphism itself.
On a finite deck square this identifies its mate with the actual covering action. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.Cohomology.ProjectionFormulaOfToposHom
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard RingedSite.hasSheafCompose_forget₂_ringCat
  additive_etaleModulesEquivalence etaleRingedPullback_additive etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal instHasSheafifyCRingedToposEtaleRingedSiteJType
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
variable (Λ : Type) [CommRing Λ] {X Y X' Y' : Scheme.{0}}
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "P" m:arg => etaleModuleDerivedInverseImage.{0,0} Λ m
local notation "F" m:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ m
local notation "LP" m:arg => etaleRingedDerivedPullback.{0,0} Λ m
local notation "RF" m:arg => etaleRingedDerivedPushforward.{0,0} Λ m
local notation "E" S:arg => etaleDerivedEquivalence.{0,0} Λ S
local notation "κ" m:arg => etaleRingedDerivedPullbackIso.{0,0} Λ m
local notation "ρ" m:arg => etaleDerivedPushforwardIso.{0,0} Λ m

section Square
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
local notation "geom" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ f g g' f' w
local notation "ten" M:arg => etaleModuleDerivedSquareBaseChange Λ f g f' g' w M
local notation "β" M:arg => squareBaseChangeMap.{1} (etaleRingedToposHomSquareTwoIso.{0,0} Λ f g f' g' w) M
local notation "src" M:arg => ((κ g).app ((F f).obj M)).symm ≪≫ (LP g).mapIso ((ρ f).app M)
local notation "tgt" M:arg => (ρ f').app ((P g').obj M) ≪≫ (RF f').mapIso ((κ g').app M).symm

/-- The normalized tensor mate equals geometric unbounded base change on the
same input, for any square of schemes. -/
theorem phaseTensor_baseChange_eq (M : DerivedCategory (sh X)) :
    ten M = (geom).app M := by
  have ht := phaseTensorSquare_ringed Λ f g f' g' w M
  have hu := NatTrans.congr_app (etaleModuleDerivedBaseChangeUnboundedTransported_eq Λ f g f' g' w) M
  simp only [etaleModuleDerivedBaseChangeUnboundedTransported, etaleRingedSquareBaseChangeTransported,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id, Functor.comp_obj] at hu
  have hg : (E Y').functor.map ((geom).app M) ≫ (tgt M).hom =
      (src M).hom ≫ (β ((E X).functor.obj M)) := by
    rw [← phaseSquare_unbounded_eq Λ f g f' g' w]
    simpa only [squareBaseChangeMap, Stacks.CategoryTheory.BaseChange.map, Iso.trans_hom, Iso.app_hom, Iso.app_inv, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc] using hu
  apply (E Y').functor.map_injective
  apply (cancel_mono (tgt M).hom).mp
  exact ht.trans hg.symm
end Square

variable (π : X ⟶ Y) [IsFinite π] (d : X ≅ X) (hd : d.hom ≫ π = π)
local notation "w" => hd.trans (Category.comp_id π).symm
local notation "bc" M:arg => etaleModuleDerivedSquareBaseChange Λ π (𝟙 Y) π d.hom (w) M

/-- Applying the tensor mate followed by descent gives the finite derived
deck action, with precisely the identity pullback on its base. -/
theorem phaseTensor_deckAction (M : DerivedCategory (sh X)) (u : (P d.hom).obj M ⟶ M) :
    bc M ≫ (F π).map u =
      (deckDerivedId Λ Y).hom.app ((F π).obj M) ≫ finiteDerivedDeckAction Λ π d hd M u := by
  rw [phaseTensor_baseChange_eq]
  exact finiteDerivedDeckAction_baseChange Λ π d hd M u

end DimensionGrowth.Fourier
