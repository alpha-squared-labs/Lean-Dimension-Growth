/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisSheafSections
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisChartModels

/-! Matching sections on a finite Galois model. The map from the original
sheaf restricted to a stage into the direct image of the geometric sheaf
is injective on all étale charts. A finite affine covering and its maps
to arithmetic charts can be realized by base change from one stage,
with compatibility over both the stage and the arithmetic charts. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.ArtinSchreierTwist
attribute [local instance] DimensionGrowth.ArtinSchreierTwist.sliceDense
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
section Sheaf
variable {Z : Scheme.{0}} {F G : Sheaf Z.smallEtaleTopology (ModuleCat.{0} Λ)}
/-- Local preimages of a section under an objectwise injective sheaf morphism glue. -/
theorem glue_injective_sections (h : F ⟶ G) (inj : ∀ V, Function.Injective (h.hom.app (op V)))
    {T : Z.Etale} {ι : Type} {N : ι → Z.Etale} (g : ∀ i, N i ⟶ T)
    (cov : Sieve.ofArrows N g ∈ Z.smallEtaleTopology T)
    (z : G.obj.obj (op T)) (b : ∀ i, F.obj.obj (op (N i)))
    (loc : ∀ i, h.hom.app _ (b i) = G.obj.map (g i).op z) :
    ∃ a, h.hom.app (op T) a = z := by
  let FF := F.obj ⋙ forget M
  let GG := G.obj ⋙ forget M
  have sh (P : Sheaf Z.smallEtaleTopology M) := (isSheaf_iff_isSheaf_of_type Z.smallEtaleTopology _).mp
    ((sheafCompose Z.smallEtaleTopology (forget M)).obj P).property
  have cg : Presieve.Arrows.Compatible GG g (fun i ↦ G.obj.map (g i).op z) := by
    intro i j W v w eq
    exact ((G.obj.map_comp_apply (g i).op v.op z).symm.trans
      ((congrArg (fun l ↦ G.obj.map l.op z) eq).trans (G.obj.map_comp_apply (g j).op w.op z)))
  have cf : Presieve.Arrows.Compatible FF g b := by
    intro i j W v w eq
    apply inj W
    change h.hom.app _ (F.obj.map v.op (b i)) = h.hom.app _ (F.obj.map w.op (b j))
    rw [h.hom.naturality_apply v.op,h.hom.naturality_apply w.op,loc,loc]
    exact cg i j W v w eq
  obtain ⟨a,ha,_⟩ := (Presieve.isSheafFor_arrows_iff FF g).mp ((sh F).isSheafFor _ cov) b cf
  obtain ⟨c,hc,huniq⟩ := (Presieve.isSheafFor_arrows_iff GG g).mp ((sh G).isSheafFor _ cov) _ cg
  refine ⟨a,(huniq (h.hom.app _ a) (fun i ↦ ?_)).trans (huniq z (fun _ ↦ rfl)).symm⟩
  exact (h.hom.naturality_apply (g i).op a).symm.trans ((congrArg (h.hom.app _) (ha i)).trans (loc i))
end Sheaf
section Stage
variable {X Y : Scheme.{0}} (s : Y ⟶ X) (T : X.Etale) (q : Y ⟶ T.left) (wq : q ≫ T.hom = s)
abbrev stageSite : T.left.Etale ⥤ X.Etale := MorphismProperty.Over.map ⊤ T.prop

instance stageSite_continuous : (stageSite T).IsContinuous T.left.smallEtaleTopology X.smallEtaleTopology := by
  let e : (sliceEquiv T).inverse ⋙ Over.forget T ≅ stageSite T := MorphismProperty.Over.iteratedSliceBackwardCompForgetIso T
  have := Functor.isContinuous_comp (sliceEquiv T).inverse (Over.forget T) T.left.smallEtaleTopology
    (X.smallEtaleTopology.over T) X.smallEtaleTopology
  exact Functor.isContinuous_of_iso e _ _

def stageChartMap (N : T.left.Etale) : (etaleBaseChange q).obj N ⟶ (etaleBaseChange s).obj ((stageSite T).obj N) :=
  chartLift s _ (Over.homMk (pullback.fst N.hom q) (by
    change pullback.fst _ _ ≫ N.hom ≫ T.hom = pullback.snd _ _ ≫ s
    rw [← Category.assoc,pullback.condition,Category.assoc,wq]))

theorem stageChartMap_natural {N V : T.left.Etale} (g : N ⟶ V) :
    (etaleBaseChange q).map g ≫ stageChartMap s T q wq V =
      stageChartMap s T q wq N ≫ (etaleBaseChange s).map ((stageSite T).map g) := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (_ ≫ pullback.lift _ _ _) ≫ _ = (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ _
    simp only [Category.assoc,pullback.lift_fst, pullback.lift_fst_assoc]
    exact pullback.lift_fst ..
  · exact (MorphismProperty.Over.w ((etaleBaseChange q).map g ≫ stageChartMap s T q wq V)).trans
      (MorphismProperty.Over.w (stageChartMap s T q wq N ≫ (etaleBaseChange s).map ((stageSite T).map g))).symm

variable (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "P" => ((stageSite T).sheafPushforwardContinuous M T.left.smallEtaleTopology X.smallEtaleTopology).obj F
local notation "G" => (arithmeticPullback s M).obj F
local notation "Q" => ((etaleBaseChange q).sheafPushforwardContinuous M T.left.smallEtaleTopology Y.smallEtaleTopology).obj (G)
theorem chartSection_comp_chart {U : X.Etale} {V W : Y.Etale}
    (k : V ⟶ (etaleBaseChange s).obj U) (h : W ⟶ V) :
    chartSection s F k ≫ (G).obj.map h.op = chartSection s F (h ≫ k) := by
  simp only [chartSection,op_comp,Functor.map_comp,Category.assoc]

theorem chartSection_comp_original {U W : X.Etale} {V : Y.Etale}
    (k : V ⟶ (etaleBaseChange s).obj W) (u : W ⟶ U) :
    F.obj.map u.op ≫ chartSection s F k = chartSection s F (k ≫ (etaleBaseChange s).map u) := by
  let η := (((etaleBaseChange s).sheafAdjunctionContinuous M X.smallEtaleTopology Y.smallEtaleTopology).unit.app F).hom
  have h : F.obj.map u.op ≫ η.app (op W) = η.app (op U) ≫ (G).obj.map ((etaleBaseChange s).map u).op :=
    η.naturality u.op
  change F.obj.map u.op ≫ η.app (op W) ≫ (G).obj.map k.op = η.app (op U) ≫ (G).obj.map (k ≫ _).op
  rw [← Category.assoc,h,Category.assoc,op_comp,Functor.map_comp]

def stageSectionMap (wq : q ≫ T.hom = s) : (P) ⟶ (Q) where
  hom.app N := chartSection s F (stageChartMap s T q wq N.unop)
  hom.naturality {A B} l := by
    have h := chartSection_comp_original s F (stageChartMap s T q wq B.unop) ((stageSite T).map l.unop)
    have h' := chartSection_comp_chart s F (stageChartMap s T q wq A.unop) ((etaleBaseChange q).map l.unop)
    exact h.trans ((congrArg (chartSection s F) (stageChartMap_natural s T q wq l.unop).symm).trans h'.symm)

theorem stageSectionMap_injective (surj : Surjective q) (N : T.left.Etale) :
    Function.Injective ((stageSectionMap s T q F wq).hom.app (op N)) := by
  change Function.Injective (chartSection s F (stageChartMap s T q wq N))
  apply chartSection_injective s F (stageChartMap s T q wq N)
  unfold stageChartMap
  rw [chartMap_lift]
  have hs : Surjective (pullback.fst N.hom q) := MorphismProperty.pullback_fst _ _ surj
  exact (pullback.fst N.hom q).surjective
end Stage
section Models
variable (K : Type) [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
  {α : Type} [Finite α] (U : α → X.Etale) [∀ a, IsAffine (U a).left]
  (W : α → (geometricFibreCone K f).pt.Etale) [∀ a, IsAffine (W a).left]
  (k : ∀ a, W a ⟶ (etaleBaseChange (etaleGaloisCone K f).pt.hom).obj (U a))
local notation "C" => etaleGaloisCone K f
local notation "S" => (C).pt.hom
local notation "D" => etaleGaloisTower K f
local notation "I" => FiniteGaloisIntermediateField K (SeparableClosure K)
def stageProjection (i : Iᵒᵖ) : (C).pt.left ⟶ ((D).obj i).left := ((C).π.app i).left
theorem stageProjection_over (i : Iᵒᵖ) : stageProjection K f i ≫ ((D).obj i).hom = S := Over.w _

/-- The same finite stage realizes all charts and maps, with the original maps recovered after base change. -/
theorem stageFamily_chartModels : ∃ i : Iᵒᵖ, ∀ a, ∃ (N : ((D).obj i).left.Etale)
    (u : (stageSite ((D).obj i)).obj N ⟶ U a)
    (d : W a ≅ (etaleBaseChange (stageProjection K f i)).obj N),
    k a = d.hom ≫ stageChartMap (S) ((D).obj i) (stageProjection K f i) (stageProjection_over K f i) N ≫
      (etaleBaseChange (S)).map u := by
  obtain ⟨i,models⟩ := chartOverFamily_descends K f U W k
  refine ⟨i,fun a ↦ ?_⟩
  obtain ⟨A,_,⟨e⟩⟩ := models a
  let T := (D).obj i
  let q := stageProjection K f i
  let δ := (chartOverCone K f (U a)).π.app i
  let B := chartOverObject K f U W k a
  let N : T.left.Etale := Scheme.Etale.mk (A.hom ≫ pullback.fst T.hom (U a).hom)
  let u : (stageSite T).obj N ⟶ U a := MorphismProperty.Over.homMk (A.hom ≫ pullback.snd T.hom (U a).hom) (by
    change (A.hom ≫ pullback.snd T.hom (U a).hom) ≫ (U a).hom = (A.hom ≫ pullback.fst T.hom (U a).hom) ≫ T.hom
    rw [Category.assoc,Category.assoc,pullback.condition])
  let sq : IsPullback (pullback.fst A.hom δ) (pullback.snd A.hom δ ≫ pullback.fst (S) (U a).hom) N.hom q :=
    (IsPullback.of_hasPullback A.hom δ).paste_vert
      (Over.isPullback_pullback_map_left (U a).hom ((C).π.app i))
  let iso := (Scheme.Etale.forget _ ⋙ Over.forget _).mapIso e.symm ≪≫ sq.isoPullback
  have pf : iso.hom ≫ pullback.fst N.hom q = e.inv.left ≫ pullback.fst A.hom δ := by
    change (e.inv.left ≫ sq.isoPullback.hom) ≫ _ = _
    rw [Category.assoc,sq.isoPullback_hom_fst]
  have ps : iso.hom ≫ pullback.snd N.hom q = (W a).hom := by
    change (e.inv.left ≫ sq.isoPullback.hom) ≫ _ = _
    rw [Category.assoc,sq.isoPullback_hom_snd,← Category.assoc]
    have w : e.inv.left ≫ pullback.snd A.hom δ = B.hom := MorphismProperty.Over.w e.inv
    rw [w]
    change ((k a).left ≫ (pullbackSymmetry _ _).hom) ≫ _ = _
    rw [Category.assoc,pullbackSymmetry_hom_comp_fst]
    exact MorphismProperty.Over.w (k a)
  let d : W a ≅ (etaleBaseChange q).obj N := MorphismProperty.Over.isoMk iso ps
  refine ⟨N,u,d,?_⟩
  let m := stageChartMap (S) T q (stageProjection_over K f i) N
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (k a).left ≫ pullback.fst _ _ =
      (d.hom.left ≫ m.left ≫ ((etaleBaseChange (S)).map u).left) ≫ pullback.fst _ _
    have mapfst : ((etaleBaseChange (S)).map u).left ≫ pullback.fst _ _ =
        pullback.fst ((stageSite T).obj N).hom (S) ≫ u.left := pullback.lift_fst ..
    have mfst : m.left ≫ pullback.fst _ _ = pullback.fst N.hom q := pullback.lift_fst ..
    simp only [Category.assoc,mapfst]
    rw [← Category.assoc m.left,mfst,← Category.assoc,show d.hom.left ≫ pullback.fst N.hom q = _ from pf]
    change (k a).left ≫ pullback.fst _ _ = (e.inv.left ≫ pullback.fst A.hom δ) ≫ A.hom ≫ pullback.snd _ _
    rw [Category.assoc,← Category.assoc (pullback.fst A.hom δ),pullback.condition,Category.assoc]
    have wδ : δ ≫ pullback.snd T.hom (U a).hom = pullback.snd (S) (U a).hom := Over.w _
    change (k a).left ≫ pullback.fst _ _ = e.inv.left ≫ pullback.snd A.hom δ ≫ δ ≫ pullback.snd T.hom (U a).hom
    rw [wδ,← Category.assoc,show e.inv.left ≫ pullback.snd A.hom δ = B.hom from MorphismProperty.Over.w e.inv]
    change _ = ((k a).left ≫ (pullbackSymmetry _ _).hom) ≫ _
    rw [Category.assoc,pullbackSymmetry_hom_comp_snd]
  · exact (MorphismProperty.Over.w (k a)).trans (MorphismProperty.Over.w (d.hom ≫ m ≫ (etaleBaseChange (S)).map u)).symm
end Models

end DimensionGrowth.EtaleField
