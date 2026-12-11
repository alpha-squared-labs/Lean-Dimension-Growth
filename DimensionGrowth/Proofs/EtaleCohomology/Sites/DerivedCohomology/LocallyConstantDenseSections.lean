/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import TauCeti.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.LocallyConstant.Basic

/-! A locally constant section vanishes if every nonempty neighbourhood
has a nonempty refinement on which that section vanishes. -/

@[expose] public noncomputable section

universe u v w
open CategoryTheory CategoryTheory.Limits Opposite

namespace DimensionGrowth.EtaleCompactSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [Ring R]

private theorem section_eq_zero_of_const {M : ModuleCat.{w} R} (F : Sheaf J (ModuleCat.{w} R))
    (q : (Functor.const Cᵒᵖ).obj M ⟶ F.obj) [Presheaf.IsLocallySurjective J q]
    [Presheaf.IsLocallyInjective J q] {X : C} (s : F.obj.obj (op X))
    (hd : ∀ {V : C} (g : V ⟶ X), ⊥ ∉ J V →
      ∃ (W : C) (h : W ⟶ V), ⊥ ∉ J W ∧ F.obj.map (h ≫ g).op s = 0) : s = 0 := by
  apply F.isSeparated X (Presheaf.imageSieve q s) (Presheaf.imageSieve_mem J q s) s 0
  rintro V g ⟨m,hm⟩
  rw [map_zero]
  by_cases hV : ⊥ ∈ J V
  · exact F.isSeparated V ⊥ hV _ _ (fun _ _ hf ↦ hf.elim)
  obtain ⟨W,h,hW,hs⟩ := hd g hV
  have hn : q.app (op W) m = F.obj.map h.op (q.app (op V) m) := by
    simpa using (q.naturality_apply h.op m)
  have hz : m = 0 := Presheaf.injective_app_of_isLocallyInjective_const J q hW (by
    rw [map_zero, hn, hm, ← Functor.map_comp_apply]
    exact hs)
  simpa [hz] using hm.symm

/-- Vanishing of a section of a locally constant module sheaf can be tested
on one nonempty refinement of each nonempty object. The coefficient module
need not be finitely generated. -/
theorem section_eq_zero_of_dense_on [HasWeakSheafify J (ModuleCat.{w} R)]
    [J.WEqualsLocallyBijective (ModuleCat.{w} R)] (F : Sheaf J (ModuleCat.{w} R))
    {P : ObjectProperty (ModuleCat.{w} R)} {X : C} (hF : F.locallyConstantSieve P X ∈ J X)
    (s : F.obj.obj (op X))
    (hd : ∀ {V : C} (g : V ⟶ X), ⊥ ∉ J V →
      ∃ (W : C) (h : W ⟶ V), ⊥ ∉ J W ∧ F.obj.map (h ≫ g).op s = 0) : s = 0 := by
  apply F.isSeparated X (F.locallyConstantSieve P X) hF s 0
  intro V g hg
  rw [map_zero]
  obtain ⟨M, _, ⟨e⟩⟩ := (F.locallyConstantSieve_apply P g).mp hg
  let t : (F.over V).obj.obj (op (Over.mk (𝟙 V))) := F.obj.map g.op s
  apply section_eq_zero_of_const (F.over V) (Sheaf.constToOver e) t
  intro W a hW
  have hne : ⊥ ∉ J W.left := by simpa [GrothendieckTopology.mem_over_iff] using hW
  obtain ⟨Z,h,hZ,hs⟩ := hd (a.left ≫ g) hne
  let d : Over.mk (h ≫ W.hom) ⟶ W := Over.homMk h
  refine ⟨_,d,?_,?_⟩
  · simpa [GrothendieckTopology.mem_over_iff] using hZ
  · change F.obj.map (h ≫ a.left).op (F.obj.map g.op s) = 0
    rw [← Functor.map_comp_apply, ← op_comp, Category.assoc]
    exact hs

end DimensionGrowth.EtaleCompactSections
