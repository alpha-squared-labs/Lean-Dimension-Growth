/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! The comparison of Ext via universal δ-functors is the map on Yoneda
classes induced by the exact functor and the representing morphism.
This identifies the map needed to compare Frobenius on module and abelian sheaves. -/

public noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open ModuleSheafCohomology

namespace DimensionGrowth.EtaleSiteComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u u'
variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{v} A]
  {B : Type u'} [Category.{v} B] [Abelian B] [HasExt.{v} B]
  (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X : A} {Y : B}

private def exactExtMorphism (c : X ⟶ F.obj Y) :
    extDeltaFunctor (𝟭 B) Y ⟶ extDeltaFunctor F X where
  app n := {
    app M := AddCommGrpCat.ofHom {
      toFun := fun z : Ext Y M n ↦ (Ext.mk₀ c).comp (z.mapExactFunctor F) (zero_add n)
      map_zero' := by simp
      map_add' := by simp [Ext.mapExactFunctor_add] }
    naturality M N f := by
      apply AddCommGrpCat.ext
      intro z
      change Ext Y M n at z
      change (Ext.mk₀ c).comp ((z.comp (Ext.mk₀ f) (add_zero n)).mapExactFunctor F) (zero_add n) =
        ((Ext.mk₀ c).comp (z.mapExactFunctor F) (zero_add n)).comp (Ext.mk₀ (F.map f)) (add_zero n)
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero] }
  comm {S} hS n := by
    apply AddCommGrpCat.ext
    intro z
    change Ext Y S.X₃ n at z
    change ((Ext.mk₀ c).comp (z.mapExactFunctor F) (zero_add n)).comp (hS.map_of_exact F).extClass rfl =
      (Ext.mk₀ c).comp ((z.comp hS.extClass rfl).mapExactFunctor F) (zero_add (n + 1))
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
    apply Ext.comp_assoc
    omega

variable [EnoughInjectives B]
  (acyclic : ∀ (I : B) [Injective I] (n : ℕ) (z : Ext X (F.obj I) (n + 1)), z = 0)
  (e : preadditiveCoyoneda.obj (op Y) ≅ F ⋙ preadditiveCoyoneda.obj (op X))

/-- The acyclicity comparison acts on every Yoneda class by applying the
exact functor and then precomposing with the image of the identity in degree zero. -/
theorem extComparisonIso_apply {M : B} {n : ℕ} (z : Ext Y M n) :
    ((extComparisonIso F X Y acyclic e n).hom.app M) z =
      (Ext.mk₀ (e.hom.app Y (𝟙 Y))).comp (z.mapExactFunctor F) (zero_add n) := by
  let D := extDeltaFunctor (𝟭 B) Y
  let E := extDeltaFunctor F X
  have : D.IsUniversal := extDeltaFunctor_isUniversal (𝟭 B) Y
    (fun I _ n a ↦ Ext.eq_zero_of_injective (show Ext Y I (n+1) from a))
  have : E.IsUniversal := extDeltaFunctor_isUniversal F X acyclic
  let e₀ : D.functor 0 ≅ E.functor 0 := Functor.leftUnitor _ ≪≫ extZeroIsoCoyoneda Y ≪≫ e ≪≫
    Functor.isoWhiskerLeft F (extZeroIsoCoyoneda X).symm
  let α : D ≅ E := DeltaFunctor.IsUniversal.isoOfIso e₀
  let β := exactExtMorphism F (e.hom.app Y (𝟙 Y))
  have eq : α.hom = β := by
    apply DeltaFunctor.IsUniversal.hom_ext_zero D
    rw [show α.hom.app 0 = e₀.hom from DeltaFunctor.IsUniversal.isoOfIso_hom_app_zero _]
    apply NatTrans.ext
    funext N
    apply AddCommGrpCat.ext
    intro a
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective Y N).surjective a
    change Ext.mk₀ (e.hom.app N (Ext.addEquiv₀ (Ext.mk₀ f))) =
      (Ext.mk₀ (e.hom.app Y (𝟙 Y))).comp ((Ext.mk₀ f).mapExactFunctor F) (zero_add 0)
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, show Ext.addEquiv₀ (Ext.mk₀ f) = f from
      Ext.addEquiv₀.apply_symm_apply f]
    apply congrArg Ext.mk₀
    have nat := DFunLike.congr_fun (congrArg (fun k ↦ k.hom) (e.hom.naturality f)) (𝟙 Y)
    change e.hom.app N (𝟙 Y ≫ f) = e.hom.app Y (𝟙 Y) ≫ F.map f at nat
    simpa using nat
  change (α.hom.app n).app M z = _
  rw [eq]
  rfl

end DimensionGrowth.EtaleSiteComparison
