/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictStageCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictStageSlice

/-! Continuity of ordinary étale sections on a cofiltered inverse system of affine étale charts. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] IsCofiltered.isConnected
variable {J : Type} [SmallCategory J] [IsCofiltered J] {X : Scheme.{0}} [IsAffine X]
    (D : J ⥤ X.Etale) (c : Cone (D ⋙ Scheme.Etale.forget X)) (lim : IsLimit c)
    [aff : ∀ i : J, IsAffine (D.obj i).left]
    {R : Type} [CommRing R] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "s" => c.pt.hom
local notation "S" => c.pt.left
local notation "G" => (arithmeticPullback (s) (ModuleCat.{0} R)).obj F
local notation "B" => etaleBaseChange (s)
local notation "M" => ModuleCat.{0} R
include lim aff in
/-- Every section on the limit comes from one stage, along its actual inverse-image map. -/
theorem etaleLimit_section_lifts (z : (G).obj.obj (op (baseObject (S)))) :
    ∃ (i : J) (v : F.obj.obj (op (D.obj i))), chartSection (s) F (etaleStageLeg D c i) v = z := by
  classical
  let E := (D ⋙ Scheme.Etale.forget X) ⋙ Over.forget X
  have : ∀ j, IsAffine (E.obj j) := aff
  have : IsAffine (S) := Scheme.isAffine_of_isLimit ((Over.forget X).mapCone c) (isLimitOfPreserves (Over.forget X) lim)
  have : CompactSpace (baseObject (S)).left := inferInstanceAs (CompactSpace (S))
  obtain ⟨n,W,affW,h,cover,Wloc⟩ := chartSection_finite_cover (s) F (baseObject (S)) z
  choose U affU k a loc using Wloc
  obtain ⟨i,models⟩ := etaleLimit_common_chartModels D c lim U W k
  choose N u d affN eq using models
  let T := D.obj i
  let q := (c.π.app i).left
  let P := ((stageSite T).sheafPushforwardContinuous M T.left.smallEtaleTopology X.smallEtaleTopology).obj F
  let μ := stageSectionMap (s) T q F (Over.w (c.π.app i))
  let b (a₀ : Fin n) : P.obj.obj (op (N a₀)) := F.obj.map (u a₀).op (a a₀)
  have cov : Set.range q ⊆ ⋃ a₀, Set.range (N a₀).hom := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨a₀,w,hw⟩ := cover y
    apply Set.mem_iUnion.mpr
    refine ⟨a₀,pullback.fst (N a₀).hom q ((d a₀).hom.left w),?_⟩
    have t : (d a₀).hom.left ≫ pullback.snd (N a₀).hom q = (W a₀).hom := MorphismProperty.Over.w _
    have eqh : (h a₀).left = (W a₀).hom := (Category.comp_id (h a₀).left).symm.trans (MorphismProperty.Over.w (h a₀))
    rw [eqh] at hw
    calc
      _ = q (pullback.snd (N a₀).hom q ((d a₀).hom.left w)) := congrArg (fun m : pullback (N a₀).hom q ⟶ T.left ↦ m ((d a₀).hom.left w)) (pullback.condition (f := (N a₀).hom) (g := q))
      _ = q ((W a₀).hom w) := congrArg q (congrArg (fun m ↦ m w) t)
      _ = q y := congrArg q hw
  have fieldLoc (a₀ : Fin n) : μ.hom.app (op (N a₀)) (b a₀) =
      (G).obj.map (toBase ((etaleBaseChange q).obj (N a₀))).op z := by
    let m := stageChartMap (s) T q (Over.w (c.π.app i)) (N a₀)
    let δ := (d a₀).hom
    let g := toBase ((etaleBaseChange q).obj (N a₀))
    have e₁ := ConcreteCategory.congr_hom (chartSection_comp_original (s) F m (u a₀)) (a a₀)
    have e₂ := ConcreteCategory.congr_hom (chartSection_comp_chart (s) F (m ≫ (B).map (u a₀)) δ) (a a₀)
    have e₃ : δ ≫ g = h a₀ := (eq_toBase _).trans (eq_toBase _).symm
    apply (ModuleCat.mono_iff_injective ((G).obj.map (d a₀).hom.op)).mp inferInstance
    change (G).obj.map δ.op (chartSection (s) F m (b a₀)) = (G).obj.map δ.op ((G).obj.map g.op z)
    exact (congrArg ((G).obj.map δ.op) e₁).trans (e₂.trans
      (((congrArg (fun f ↦ chartSection (s) F f (a a₀)) (eq a₀).symm).trans ((loc a₀).symm)).trans
        ((congrArg (fun t ↦ (G).obj.map t.op z) e₃.symm).trans ((G).obj.map_comp_apply g.op δ.op z))))
  let D' := etaleStageSlice D i
  let c' := etaleStageSliceCone D c i
  have : IsAffine T.left := aff i
  have : ∀ j : Over i, IsAffine (D'.obj j).left := fun j ↦ aff j.left
  obtain ⟨j,v,hv⟩ := etaleLimit_lift_along_map D' c' (etaleStageSliceIsLimit D c i lim) P (G) μ N z b cov fieldLoc
    (fun n a h ↦ (stageSectionMap_zero_iff (s) T q _ F n a).mp h)
  let e := etaleSliceStageIso D i j
  let k₀ := etaleStageLeg D c j.left
  let k₁ := etaleStageLeg D' c' j
  let m := stageChartMap (s) T q (Over.w (c.π.app i)) (D'.obj j)
  refine ⟨j.left,F.obj.map e.inv.op v,?_⟩
  have e₁ := ConcreteCategory.congr_hom (chartSection_comp_original (s) F k₀ e.inv) v
  have e₂ := ConcreteCategory.congr_hom (chartSection_comp_chart (s) F m k₁) v
  exact e₁.trans ((congrArg (fun t ↦ chartSection (s) F t v) (etaleSliceStage_leg D c i j).symm).trans (e₂.symm.trans hv))
local notation "H" => kanStages D c (s) (baseObject (S)) (etaleLimitTerminalPresentation D c)
include lim aff in
/-- Ordinary sections of any étale module sheaf commute with this inverse limit. -/
theorem etaleLimit_sectionComparison_bijective : Function.Bijective (chartSectionComparison (s) F (H)) := by
  have hc (j : J) : CompactSpace (D.obj j).left := by have := aff j; infer_instance
  have ha {i j : J} (v : i ⟶ j) : IsAffineHom (D.map v).left := by
    have := aff i
    have := aff j
    exact isAffineHom_of_isAffine _
  refine ⟨limitSectionComparison_injective D c F (isLimitOfPreserves (Over.forget X) lim),fun z ↦ ?_⟩
  obtain ⟨i,v,hv⟩ := etaleLimit_section_lifts D c lim F z
  exact ⟨colimit.ι (chartSectionDiagram (s) F (H)) (op i) v,
    (ConcreteCategory.congr_hom (colimit.ι_desc (chartSectionCocone (s) F (H)) (op i)) v).trans hv⟩

section Strict
variable {A T : Scheme.{0}} [IsAffine T] {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ A)
    (f : T ⟶ A) [IsAffineHom f] (P : Sheaf T.smallEtaleTopology (ModuleCat.{0} R))
/-- In degree zero the direct-image stalk of an affine source over its base
identifies with the sections of the pullback to the strict local fibre. -/
theorem strictDirectImageSectionMap_bijective : Function.Bijective (strictDirectImageSectionMap t f P) := by
  let N := chartEtaleDiagram t ⋙ etaleBaseChange f
  let c₀ := (Over.pullback f).mapCone (EtaleBaseChange.chartOverCone t)
  have aff₀ (i : smallPointedChart t) : IsAffine (N.obj i).left :=
    inferInstanceAs (IsAffine ((strictFibreDiagram t f).obj i))
  let germs := (Functor.Elements.π (Scheme.pointSmallEtale t).fiber).op ⋙ ((EtaleBaseChange.push f R).obj P).obj
  apply (etaleLimit_sectionComparison_bijective N c₀ (isLimitOfPreserves _ (EtaleBaseChange.chartOverIsLimit t)) P).comp
    (Functor.Final.colimitIso (chartInclusion t).op germs).toLinearEquiv.symm.bijective
/-- The degree-zero comparison map is an isomorphism of modules. -/
theorem strictDirectImageSectionMap_isIso : IsIso (strictDirectImageSectionMap t f P) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (strictDirectImageSectionMap_bijective t f P)
end Strict
end DimensionGrowth.EtaleField
