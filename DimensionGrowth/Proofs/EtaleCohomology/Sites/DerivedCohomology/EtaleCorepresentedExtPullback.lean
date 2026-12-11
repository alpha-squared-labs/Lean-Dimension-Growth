/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.ExactExtCocycles

/-! Pullback of right-derived corepresented functors along an exact functor.
The ordinary square can be any natural transformation compatible with the map
of corepresenting objects. It need not be an isomorphism. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite HomologicalComplex
open ModuleSheafCohomology Stacks.Cohomology.ModuleComparison
namespace DimensionGrowth.EtaleBaseChange.DerivedComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u₀ u₁
variable {A : Type u₀} [Category.{v} A] [Abelian A] [HasExt.{v} A]
  {B : Type u₁} [Category.{v} B] [Abelian B] [HasExt.{v} B]
local notation "CC" f:arg => (f).mapHomologicalComplex (.up ℕ)
local notation "ntCC" f:arg => NatTrans.mapHomologicalComplex f (.up ℕ)

private def corepresentedCycles {Z Y : B} (I : InjectiveResolution Z) (H : B ⥤ AddCommGrpCat.{v}) [H.Additive]
    (a : H ≅ preadditiveCoyoneda.obj (op Y)) (n : ℕ) :
    (extLeftHomologyData I Y n).K ⟶ ((CC H).obj I.cocomplex).cycles (n+1) :=
  (extLeftHomologyData I Y n).cyclesIso.inv ≫
    (((CC (preadditiveCoyoneda.obj (op Y))).obj I.cocomplex).cyclesIsoSc' n (n+1) (n+2) (by simp) (by simp)).inv ≫
    cyclesMap ((ntCC a.inv).app I.cocomplex) (n+1)

@[reassoc]
private theorem corepresentedCycles_i {Z Y : B} (I : InjectiveResolution Z) (H : B ⥤ AddCommGrpCat.{v}) [H.Additive]
    (a : H ≅ preadditiveCoyoneda.obj (op Y)) (n : ℕ) :
    corepresentedCycles I H a n ≫ ((CC H).obj I.cocomplex).iCycles (n+1) =
      (extLeftHomologyData I Y n).i ≫ a.inv.app (I.cocomplex.X (n+1)) :=
  extReadingCollapse3 _ _ _ _ _ _ _ _
    (cyclesMap_i ((ntCC a.inv).app I.cocomplex) (n+1))
    (cyclesIsoSc'_inv_iCycles _ n (n+1) (n+2) (by simp) (by simp))
    (ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles (extLeftHomologyData I Y n))

variable (P : B ⥤ A) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (H : B ⥤ AddCommGrpCat.{v}) (G : A ⥤ AddCommGrpCat.{v}) [H.Additive] [G.Additive]
  {Y : B} {X : A} (a : H ≅ preadditiveCoyoneda.obj (op Y)) (d : G ≅ preadditiveCoyoneda.obj (op X))
  (b : X ⟶ P.obj Y) (r : H ⟶ P ⋙ G)
  (hr : ∀ (W : B) (t : Y ⟶ W), d.inv.app (P.obj W) (b ≫ P.map t) = r.app W (a.inv.app W t))

omit [PreservesFiniteLimits P] [PreservesFiniteColimits P] in
include hr in
private theorem corepresentedCycles_pullback {Z : B} (I : InjectiveResolution Z)
    (J : InjectiveResolution (P.obj Z))
    (φ : (CC P).obj I.cocomplex ⟶ J.cocomplex) (n : ℕ) :
    AddCommGrpCat.ofHom (extCocycleComp P I J φ b n) ≫ corepresentedCycles J G d n =
      corepresentedCycles I H a n ≫ cyclesMap ((ntCC r).app I.cocomplex ≫ (CC G).map φ) (n+1) := by
  apply (cancel_mono (((CC G).obj J.cocomplex).iCycles (n+1))).mp
  simp only [Category.assoc, corepresentedCycles_i, cyclesMap_i, corepresentedCycles_i_assoc]
  ext t
  change d.inv.app _ (b ≫ P.map t.val ≫ φ.f (n+1)) = G.map (φ.f (n+1)) (r.app _ (a.inv.app _ t.val))
  let f : Y ⟶ I.cocomplex.X (n+1) := t.val
  have hnat : d.inv.app _ ((b ≫ P.map f) ≫ φ.f (n+1)) =
      G.map (φ.f (n+1)) (d.inv.app _ (b ≫ P.map f)) := NatTrans.naturality_apply d.inv _ _
  exact (congrArg (fun k ↦ d.inv.app _ k) (Category.assoc b (P.map f) _).symm).trans
    (hnat.trans (congrArg (fun k ↦ G.map (φ.f (n+1)) k) (hr _ f)))

variable [HasInjectiveResolutions A] [HasInjectiveResolutions B] [PreservesFiniteLimits H] [PreservesFiniteLimits G]
local notation "I" Z:arg => injectiveResolution Z

private theorem corepresentedCycles_class (Z : B) (n : ℕ) :
    (extLeftHomologyData (I Z) Y n).π ≫ (extFunctorObjIsoRightDerived H Y a (n+1)).hom.app Z =
      corepresentedCycles (I Z) H a n ≫ ((CC H).obj (I Z).cocomplex).homologyπ (n+1) ≫
        ((I Z).isoRightDerivedObj H (n+1)).inv := by
  simpa only [corepresentedCycles,Category.assoc] using
    extFunctorObjIsoRightDerived_succ_π_comp H Y a Z n (by simp) (by simp)

include hr in
/-- In positive degree the inverse-image map on Ext, evaluated under the two
corepresentations, is the map on homology induced by any lift to resolutions. -/
theorem corepresentedExt_pullback_succ (Z : B) (n : ℕ)
    (φ : (CC P).obj (I Z).cocomplex ⟶ (I (P.obj Z)).cocomplex)
    (hφ : P.map ((I Z).ι.f 0) ≫ φ.f 0 = (I (P.obj Z)).ι.f 0) :
    (extMapComp P b (n+1)).app Z ≫ (extFunctorObjIsoRightDerived G X d (n+1)).hom.app (P.obj Z) =
      (extFunctorObjIsoRightDerived H Y a (n+1)).hom.app Z ≫ ((I Z).isoRightDerivedObj H (n+1)).hom ≫
        homologyMap ((ntCC r).app (I Z).cocomplex ≫ (CC G).map φ) (n+1) ≫
        ((I (P.obj Z)).isoRightDerivedObj G (n+1)).inv := by
  apply (cancel_epi (extLeftHomologyData (I Z) Y n).π).mp
  rw [reassoc_of% (extMapComp_π P _ _ φ hφ b n), corepresentedCycles_class,
    reassoc_of% (corepresentedCycles_class H a Z n)]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, corepresentedCycles_pullback P H G a d b r hr, Category.assoc,
    homologyπ_naturality_assoc]

include hr in
/-- In degree zero the Ext pullback is ordinary restriction under the canonical
identifications with the zeroth right derived functors. -/
theorem corepresentedExt_pullback_zero (Z : B) :
    (extMapComp P b 0).app Z ≫ (extFunctorObjIsoRightDerived G X d 0).hom.app (P.obj Z) =
      (extFunctorObjIsoRightDerived H Y a 0).hom.app Z ≫ H.rightDerivedZeroIsoSelf.hom.app Z ≫
        r.app Z ≫ G.toRightDerivedZero.app (P.obj Z) := by
  simp only [extFunctorObjIsoRightDerived_zero, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Category.assoc, Functor.rightDerivedZeroIsoSelf_inv, Functor.rightDerivedZeroIsoSelf_inv_hom_id_app_assoc]
  ext z
  obtain ⟨t, rfl⟩ := (Ext.mk₀_bijective Y Z).2 z
  change G.toRightDerivedZero.app _ (d.inv.app _ (Ext.addEquiv₀
    ((Ext.mk₀ b).comp ((Ext.mk₀ t).mapExactFunctor P) (zero_add 0)))) =
    G.toRightDerivedZero.app _ (r.app Z (a.inv.app Z (Ext.addEquiv₀ (Ext.mk₀ t))))
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  simpa only [← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply] using
    congrArg (fun k ↦ G.toRightDerivedZero.app (P.obj Z) k) (hr Z t)

end DimensionGrowth.EtaleBaseChange.DerivedComparison
