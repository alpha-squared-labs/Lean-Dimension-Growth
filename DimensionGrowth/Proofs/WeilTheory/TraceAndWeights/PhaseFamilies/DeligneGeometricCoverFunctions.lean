/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneTwistConstantDescent
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneAdicDeckCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExamplesSheaves.ConstantModuleSheafSections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IntegralModuleBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction

/-! The coefficient functions on a finite arithmetic cover commute with
base change in the full coefficient module. On the geometric base, an
isomorphism of the two covers therefore compares the arithmetic towers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]

def constantCoefficientFunctionsIso (X : Scheme.{0}) :
    constantSheaf X.smallEtaleTopology (ModuleCat.{1} Λ) ≅ locallyConstantCoefficient Λ X := by
  refine NatIso.ofComponents (smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0,0} Λ X) ?_
  intro M N f
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ ((locallyConstantCoefficient Λ X).obj N).property
  change toSheafify _ _ ≫ sheafifyMap _ ((Functor.const _).map f) ≫ _ =
    toSheafify _ _ ≫ (constantSheafToSmallEtaleLocallyConstantMapsModule Λ X M).hom ≫ _
  rw [← Category.assoc,← toSheafify_naturality,Category.assoc]
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (constantSheafToSmallEtaleLocallyConstantMapsModule Λ X N).hom.app V ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj N)).app V (f x)) =
    LocallyConstant.mapₗ Λ f.hom ((constantSheafToSmallEtaleLocallyConstantMapsModule Λ X M).hom.app V ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj M)).app V x))
  rw [constantSheafToSmallEtaleLocallyConstantMapsModule_unit,constantSheafToSmallEtaleLocallyConstantMapsModule_unit]
  rfl

local notation "pb" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "pf" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "lc" X:arg => locallyConstantCoefficient Λ X

def coefficientFunctionsPullback {X Y : Scheme.{0}} (g : X ⟶ Y) :
    (lc Y) ⋙ (pb g) ≅ (lc X) :=
  Functor.isoWhiskerRight (constantCoefficientFunctionsIso Λ Y).symm _ ≪≫
    etaleModuleInverseImageConstantIso Λ g ≪≫ constantCoefficientFunctionsIso Λ X

variable {X Y X' Y' : Scheme.{0}} (π : X ⟶ Y) (π' : X' ⟶ Y') (a : Y' ⟶ Y)
    (b : X' ⟶ X) (sq : IsPullback π' b a π) [IsIntegralHom π]

def coverFunctionsBaseChange :
    (lc X) ⋙ (pf π) ⋙ (pb a) ≅ (lc X') ⋙ (pf π') := by
  have := isIso_etaleModuleBaseChange_of_isIntegralHom Λ π π' a b sq
  exact Functor.isoWhiskerLeft _ (asIso (etaleModuleBaseChange Λ π π' a b sq.w)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (coefficientFunctionsPullback Λ b) _

section Over
variable {P P' S : Scheme.{0}} (p : P ⟶ S) (p' : P' ⟶ S) (e : P' ≅ P) (w : e.hom ≫ p = p')

private theorem pullFunctionsOver_id (p : P ⟶ S) (M : ModuleCat.{1} Λ) :
    locallyConstantPushforwardMap.{0,0} Λ M p p (𝟙 _) (Category.id_comp _) = 𝟙 (((lc P) ⋙ (pf p)).obj M) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  rw [locallyConstantPushforwardMap_hom_app]
  have eq : pullback.map V.unop.hom p V.unop.hom p (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  rw [eq]
  rfl

def coverFunctionsIsoOver : (lc P) ⋙ (pf p) ≅ (lc P') ⋙ (pf p') := by
  have w' : e.inv ≫ p' = p := by rw [← w,Iso.inv_hom_id_assoc]
  refine NatIso.ofComponents (fun M ↦ {
    hom := locallyConstantPushforwardMap.{0,0} Λ M p p' e.hom w
    inv := locallyConstantPushforwardMap.{0,0} Λ M p' p e.inv w'
    hom_inv_id := by rw [locallyConstantPushforwardMap_comp]; simpa only [Functor.comp_obj,locallyConstantCoefficient,Iso.inv_hom_id] using pullFunctionsOver_id Λ p M
    inv_hom_id := by rw [locallyConstantPushforwardMap_comp]; simpa only [Functor.comp_obj,locallyConstantCoefficient,Iso.hom_inv_id] using pullFunctionsOver_id Λ p' M }) ?_
  intro M N f
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  rfl
end Over

end DimensionGrowth.Deligne
