/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitParameterCohomology
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback.Comp

/-! Injectivity of the restriction of a global class to a test étale
scheme if a retraction of the original parameter lifts to this test. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections TauCeti.CategoryTheory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}

private theorem precomp_injective_of_iso {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C]
    {A B D : C} {i : ℕ} (f : A ⟶ B) [IsIso f] :
    Function.Injective (fun x : Ext B D i ↦ (Ext.mk₀ f).comp x (zero_add i)) := by
  intro x y h
  have t := congrArg (fun z : Ext A D i ↦ (Ext.mk₀ (inv f)).comp z (zero_add i)) h
  simpa only [Ext.mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, Ext.mk₀_id_comp] using t

private theorem mapExt_injective_of_isoId {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C]
    (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (e : F ≅ 𝟭 _)
    {A B : C} {n : ℕ} : Function.Injective (fun x : Ext A B n ↦ x.mapExactFunctor F) := by
  intro x y h
  have z := congrArg (fun t : Ext (F.obj A) (F.obj B) n ↦ t.comp (Ext.mk₀ (e.hom.app B)) (add_zero n)) h
  apply precomp_injective_of_iso (e.hom.app A)
  simpa only [Ext.mapExactFunctor_comp_mk₀_natTransApp, Ext.id_mapExactFunctor] using z

private theorem test_end_injective {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    [HasSheafify J Ab] [HasExt.{0} (Sheaf J Ab)]
    (T : Sheaf J Ab ⥤ Sheaf J Ab) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (e : T ≅ 𝟭 _) (u : C ⥤ C)
    (c : u ⋙ freeYonedaSheafFunctor J ⟶ freeYonedaSheafFunctor J ⋙ T)
    (F : Sheaf J Ab) (n : ℕ) {Y : C} (a : Y ⟶ u.obj Y)
    (h : IsIso ((freeYonedaSheafFunctor J).map a ≫ c.app Y)) :
    Function.Injective (Sheaf.H'.pullback T c F n a) := by
  intro x y hxy
  apply mapExt_injective_of_isoId T e
  apply precomp_injective_of_iso ((freeYonedaSheafFunctor J).map a ≫ c.app Y)
  exact (Sheaf.H'.pullback_apply T c F n a x).symm.trans (hxy.trans (Sheaf.H'.pullback_apply T c F n a y))

set_option maxHeartbeats 550000 in
private theorem test_comp_injective {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {J : GrothendieckTopology C} {L : GrothendieckTopology D}
    [HasSheafify J Ab] [HasSheafify L Ab] [HasExt.{0} (Sheaf J Ab)] [HasExt.{0} (Sheaf L Ab)]
    (T : Sheaf J Ab ⥤ Sheaf L Ab) (U : Sheaf L Ab ⥤ Sheaf J Ab)
    [T.Additive] [U.Additive] [PreservesFiniteLimits T] [PreservesFiniteLimits U]
    [PreservesFiniteColimits T] [PreservesFiniteColimits U] (e : T ⋙ U ≅ 𝟭 _)
    (v : C ⥤ D) (u : D ⥤ C)
    (c : v ⋙ freeYonedaSheafFunctor L ⟶ freeYonedaSheafFunctor J ⋙ T) [IsIso c]
    (b : u ⋙ freeYonedaSheafFunctor J ⟶ freeYonedaSheafFunctor L ⋙ U) [IsIso b]
    (F : Sheaf J Ab) (n : ℕ) {Y : C} {V : D} (a : V ⟶ v.obj Y) (d : Y ⟶ u.obj V)
    [IsIso (d ≫ u.map a)] : Function.Injective (Sheaf.H'.pullback T c F n a) := by
  let k := Functor.whiskerLeft v b ≫ Functor.whiskerRight c U
  have good : IsIso ((freeYonedaSheafFunctor J).map (d ≫ u.map a) ≫ k.app Y) := by
    change IsIso ((freeYonedaSheafFunctor J).map (d ≫ u.map a) ≫ b.app _ ≫ U.map (c.app _))
    infer_instance
  have inj := test_end_injective (T ⋙ U) e (v ⋙ u) k F n (d ≫ u.map a) good
  intro x y h
  apply inj
  have eq := congrArg (fun z ↦ Sheaf.H'.pullback U b (T.obj F) n d z) h
  change (Sheaf.H'.pullback T c F n a ≫ Sheaf.H'.pullback U b (T.obj F) n d) x =
    (Sheaf.H'.pullback T c F n a ≫ Sheaf.H'.pullback U b (T.obj F) n d) y at eq
  rw [Sheaf.H'.pullback_comp_pullback] at eq
  exact eq

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (V : X.Etale)
local notation "J" S:arg => Scheme.smallEtaleTopology S
local notation "u" g:arg => etaleBaseChange g
local notation "pb" g:arg => arithmeticPullback g Ab
local notation "cy" g:arg => (u g).freeYonedaSheafToSheafPullback _ _
variable (G : Sheaf Y.smallEtaleTopology Ab) (n : ℕ)
local instance pullbackExact {Z W : Scheme.{0}} (h : Z ⟶ W) : PreservesFiniteLimits (pb h) := pullbackAbelianFiniteLimits h

private def terminalTestMap : V ⟶ (u f).obj (baseObject Y) :=
  MorphismProperty.Over.homMk (pullback.lift (V.hom ≫ f) V.hom (show (V.hom ≫ f) ≫ 𝟙 Y = V.hom ≫ f from Category.comp_id _)) (pullback.lift_snd ..)

/-- Pull a class at the terminal site object back to an étale test on the total scheme. -/
@[no_expose] def splitEtale_testMap :
    AddCommGrpCat.of (G.H'.{0} n (baseObject Y)) ⟶ AddCommGrpCat.of (((pb f).obj G).H'.{0} n V) :=
  Sheaf.H'.pullback (pb f) (cy f) G n (terminalTestMap f V)

/-- If the section lifts to the test object, restriction of a global class
from the original space to this test is injective. -/
theorem splitEtale_testMap_injective (s : Y ⟶ X) (w : s ≫ f = 𝟙 _)
    (h : Y ⟶ V.left) (lift : h ≫ V.hom = s) : Function.Injective (splitEtale_testMap f V G n) := by
  let d : baseObject Y ⟶ (u s).obj V :=
    MorphismProperty.Over.homMk (pullback.lift h (𝟙 _) (by simpa using lift)) (pullback.lift_snd ..)
  let t := sectionTerminal Y
  let t' := t.isTerminalObj (u f) _
  let t'' := t'.isTerminalObj (u s) _
  have : IsIso (d ≫ (u s).map (terminalTestMap f V)) := by
    rw [t''.hom_ext (d ≫ _) (t.uniqueUpToIso t'').hom]
    infer_instance
  have := pullbackAbelianFiniteLimits f
  have := pullbackAbelianFiniteLimits s
  exact test_comp_injective (pb f) (pb s) (splitParameter_pullbackIso f s w) (u f) (u s)
    (cy f) (cy s) G n (terminalTestMap f V) d

/-- The test maps are restrictions of one section of the cohomology presheaf. -/
theorem splitEtale_testMap_restrict {V' : X.Etale} (i : V' ⟶ V) :
    splitEtale_testMap f V G n ≫ (((pb f).obj G).cohomologyPresheaf n).map i.op =
      splitEtale_testMap f V' G n := by
  unfold splitEtale_testMap
  rw [Sheaf.H'.pullback_comp_map]
  exact congrArg _ (((sectionTerminal Y).isTerminalObj (u f) _).hom_ext _ _)

end DimensionGrowth.EndpointOrthogonality
