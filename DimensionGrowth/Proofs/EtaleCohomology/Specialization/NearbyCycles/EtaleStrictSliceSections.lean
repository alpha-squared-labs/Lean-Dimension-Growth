/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictSectionLifting
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalChartModels

/-! Vanishing of a section in an étale slice and comparison along a chosen stage. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
local notation "M" => ModuleCat.{0} R

/-- Pullback to the chosen chart kills a section precisely over its vanishing open. -/
theorem chartSection_zero_iff (p : Y ⟶ X) (F : Sheaf X.smallEtaleTopology M)
    {U : X.Etale} {V : Y.Etale} (k : V ⟶ (etaleBaseChange p).obj U) (a : F.obj.obj (op U)) :
    chartSection p F k a = 0 ↔ Set.range (chartMap p V k).left ⊆ (sectionVanishingOpen F U a : Set U.left) := by
  refine ⟨chartSection_range_vanishes p F k a,fun h ↦ ?_⟩
  let O := sectionVanishingOpen F U a
  let N := Scheme.Etale.mk (O.ι ≫ U.hom)
  let j : N ⟶ U := MorphismProperty.Over.homMk O.ι rfl
  let f := chartMap p V k
  have inside : Set.range f.left ⊆ Set.range O.ι := by rwa [Scheme.Opens.range_ι]
  let l := IsOpenImmersion.lift O.ι f.left inside
  have fac : l ≫ O.ι = f.left := IsOpenImmersion.lift_fac _ _ _
  let b : Over.mk (V.hom ≫ p) ⟶ (Scheme.Etale.forget _).obj N := Over.homMk l (by
    change l ≫ O.ι ≫ U.hom = V.hom ≫ p
    rw [← Category.assoc,fac]
    exact Over.w f)
  let v := chartLift p V b
  have eq : v ≫ (etaleBaseChange p).map j = k := by
    rw [← chartLift_map p V (v ≫ _), chartMap_comp]
    change chartLift p V (chartMap p V (chartLift p V b) ≫ _) = _
    rw [chartMap_lift]
    exact (congrArg (chartLift p V) (Over.OverMorphism.ext fac : b ≫ (Scheme.Etale.forget _).map j = f)).trans (chartLift_map p V k)
  have g : F.obj.map j.op a = 0 := section_map_zero_of_range_subset F j a (fun y ↦ y.property)
  have hh := ConcreteCategory.congr_hom (chartSection_comp_original p F v j) a
  rw [eq] at hh
  exact hh.symm.trans ((congrArg (chartSection p F v) g).trans (map_zero _))

/-- Restricting the site to an étale stage preserves the open where a section vanishes. -/
theorem stageSectionVanishingOpen (T : X.Etale) (F : Sheaf X.smallEtaleTopology M)
    (N : T.left.Etale) (a : F.obj.obj (op ((stageSite T).obj N))) :
    sectionVanishingOpen (((stageSite T).sheafPushforwardContinuous M _ _).obj F) N a =
      sectionVanishingOpen F ((stageSite T).obj N) a := by
  ext x
  constructor
  · rintro ⟨W,h,hit,zero⟩
    exact ⟨(stageSite T).obj W,(stageSite T).map h,hit,zero⟩
  · rintro ⟨W,h,hit,zero⟩
    let W' := Scheme.Etale.mk (h.left ≫ N.hom)
    let h' : W' ⟶ N := MorphismProperty.Over.homMk h.left rfl
    let e : (stageSite T).obj W' ⟶ W := MorphismProperty.Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ W.hom = (h.left ≫ N.hom) ≫ T.hom
      rw [Category.id_comp,Category.assoc]
      exact (MorphismProperty.Over.w h).symm)
    have eq : (stageSite T).map h' = e ≫ h := MorphismProperty.Over.Hom.ext (Category.id_comp h.left).symm
    refine ⟨W',h',hit,?_⟩
    change F.obj.map ((stageSite T).map h').op a = 0
    rw [eq,op_comp,Functor.map_comp_apply,zero,map_zero]

section Comparison
variable (s : Y ⟶ X) (T : X.Etale) (q : Y ⟶ T.left) (w : q ≫ T.hom = s)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "Q" => etaleBaseChange q
local notation "P" => ((stageSite T).sheafPushforwardContinuous M T.left.smallEtaleTopology X.smallEtaleTopology).obj F
/-- On every further chart the two restrictions kill exactly the same sections. -/
theorem stageSectionChart_zero_iff {W : Y.Etale} (N : T.left.Etale) (k : W ⟶ (Q).obj N)
    (a : F.obj.obj (op ((stageSite T).obj N))) :
    chartSection s F (k ≫ stageChartMap s T q w N) a = 0 ↔ chartSection q (P) k a = 0 := by
  rw [chartSection_zero_iff,chartSection_zero_iff,stageSectionVanishingOpen]
  have same : (chartMap s W (k ≫ stageChartMap s T q w N)).left = (chartMap q W k).left := by
    change (k.left ≫ (stageChartMap s T q w N).left) ≫ pullback.fst _ _ = k.left ≫ pullback.fst _ _
    have eq : (stageChartMap s T q w N).left ≫ pullback.fst _ _ = pullback.fst N.hom q := pullback.lift_fst ..
    rw [Category.assoc,eq]
  rw [same]
  exact ⟨fun h ↦ h,fun h ↦ h⟩

end Comparison

/-- The original and restricted sheaves detect the same relations after base change. -/
theorem stageSectionMap_zero_iff (p : Y ⟶ X) (T : X.Etale) (q : Y ⟶ T.left)
    (w : q ≫ T.hom = p) (F : Sheaf X.smallEtaleTopology M) (N : T.left.Etale)
    (a : F.obj.obj (op ((stageSite T).obj N))) :
    (stageSectionMap p T q F w).hom.app (op N) a = 0 ↔ chartSection q
      (((stageSite T).sheafPushforwardContinuous M _ _).obj F) (𝟙 ((etaleBaseChange q).obj N)) a = 0 := by
  change chartSection p F (stageChartMap p T q w N) a = 0 ↔ _
  simpa only [Category.id_comp] using stageSectionChart_zero_iff p T q w F N (𝟙 _) a

end DimensionGrowth.EtaleField
