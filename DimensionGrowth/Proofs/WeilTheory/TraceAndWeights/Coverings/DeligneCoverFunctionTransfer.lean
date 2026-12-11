/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricPermutationTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LocallyConstantSelfMapTwist
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedImmersionTwistCompat

/-! Compare the two presentations of Frobenius on cover functions:
pullback on the cover and direct image along the base endomorphism. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (Λ : Type) [CommRing Λ] (M : ModuleCat.{1} Λ) {X Y : Scheme.{0}} (f : X ⟶ Y)
  (h : X ⟶ X) (u : X ⟶ Y) (eq : h ≫ f = u)
local notation "pf" g:arg => etaleModuleDirectImage.{0,0} Λ g

private theorem selfMapComparison (W : Y.Etale) :
    ((smallEtaleBaseChangeComp' h f u eq.symm).hom.app W).left ≫
        pullback.fst ((smallEtaleBaseChange f).obj W).hom h =
      pullback.map W.hom u W.hom f (𝟙 _) h (𝟙 _) (by simp) (by simp [eq]) := by
  have h₁ := smallEtaleBaseChangeComp'_fst_fst h f u eq.symm W
  have hc := pullback.condition (f := ((smallEtaleBaseChange f).obj W).hom) (g := h)
  have hw := MorphismProperty.Over.w ((smallEtaleBaseChangeComp' h f u eq.symm).hom.app W)
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans (h₁.trans ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm)
  · rw [Category.assoc]
    change _ ≫ pullback.fst ((smallEtaleBaseChange f).obj W).hom h ≫ ((smallEtaleBaseChange f).obj W).hom = _
    rw [hc,← Category.assoc]
    exact (congrArg (· ≫ h) hw).trans (pullback.lift_snd _ _ _).symm

private theorem pullFunctionsAlongSelfMap :
    (coverFunctionMap Λ f u h eq).app M =
      (pf f).map (locallyConstantToDirectImage.{0,0} Λ M h) ≫
        (etaleModuleDirectImageComp.{0,0} Λ h f u eq.symm).hom.app _ := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun W => ?_))
  change (locallyConstantPushforwardMap Λ M f u h eq).hom.app W = _
  rw [locallyConstantPushforwardMap_hom_app]
  change _ = (locallyConstantToDirectImage.{0,0} Λ M h).hom.app (op ((smallEtaleBaseChange f).obj W.unop)) ≫
    ((etaleModuleDirectImageComp.{0,0} Λ h f u eq.symm).hom.app
      (smallEtaleLocallyConstantMapsModuleSheaf.{0,0} Λ X M)).hom.app W
  rw [etaleModuleDirectImageComp_hom_app_hom_app,locallyConstantToDirectImage_hom_app,← selfMapComparison f h u eq W.unop]
  rfl

variable (s : Y ⟶ Y) (w : h ≫ f = f ≫ s)
private theorem transfer_eq :
    directImageTwistTransfer.{0,0} Λ f h s w =
      (etaleModuleDirectImageComp.{0,0} Λ h f (f ≫ s) w.symm).hom ≫
      (etaleModuleDirectImageComp.{0,0} Λ f s (f ≫ s) rfl).inv := by
  let T (v : X ⟶ Y) (a : v = h ≫ f) (b : v = f ≫ s) :=
    (etaleModuleDirectImageComp.{0,0} Λ h f v a).hom ≫ (etaleModuleDirectImageComp.{0,0} Λ f s v b).inv
  have eqT (v v' : X ⟶ Y) (r : v = v') (a b a' b') : T v a b = T v' a' b' := by
    subst v'
    rfl
  exact eqT _ _ w rfl w w.symm rfl

theorem coverFunctionMap_twistTransfer :
    (coverFunctionMap Λ f (f ≫ s) h w).app M ≫ (coverFunctionDirectImageComp Λ f s).hom.app M =
      (pf f).map (locallyConstantToDirectImage.{0,0} Λ M h) ≫
        (directImageTwistTransfer.{0,0} Λ f h s w).app ((locallyConstantCoefficient Λ X).obj M) := by
  rw [pullFunctionsAlongSelfMap Λ M f h (f ≫ s) w,transfer_eq]
  rfl_cat

end DimensionGrowth.Deligne
