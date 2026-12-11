/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisSectionDescent

/-! Degree-zero étale continuity over a field, as used in SGA 7 I,
Exp. I, 4.2(ii)(c). For any quasi-compact scheme and any module sheaf,
every section over a separable closure descends to a finite Galois
subextension. The comparison is the canonical map induced by pullback. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Λ : Type} [CommRing Λ] (K : Type) [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "M" => ModuleCat.{0} Λ
local notation "D" => etaleGaloisTower K f
local notation "C" => etaleGaloisCone K f
local notation "Y" => (geometricFibreCone K f).pt
local notation "S" => (C).pt.hom
local notation "G" => (arithmeticPullback (S) M).obj F
local notation "I" => FiniteGaloisIntermediateField K (SeparableClosure K)
local notation "V" => baseObject (Y)
local notation "H" => kanStages (D) (C) (S) V (terminalChartIso K f)

def terminalStageChart (i : Iᵒᵖ) : V ⟶ (etaleBaseChange (S)).obj ((D).obj i) :=
  ((H).obj (op i)).hom.unop

theorem terminalStageChart_fst (i : Iᵒᵖ) :
    (terminalStageChart K f i).left ≫ pullback.fst ((D).obj i).hom (S) = stageProjection K f i := by
  have h := chartMap_lift (S) (V) ((terminalChartIso K f).inv ≫ (C).π.app i)
  change (chartMap (S) (V) (terminalStageChart K f i)).left = _
  exact (congrArg Over.Hom.left h).trans (Category.id_comp _)

theorem finiteGaloisSectionsComparison_ι (i : Iᵒᵖ) : colimit.ι ((D).op ⋙ F.obj) (op i) ≫
    finiteGaloisSectionsComparison K f F = chartSection (S) F (terminalStageChart K f i) :=
  colimit.ι_desc (chartSectionCocone (S) F (H)) (op i)

/-- Every geometric section has a single representative on a finite Galois model. -/
theorem finiteGaloisSections_stage_lift [CompactSpace X] (z : (G).obj.obj (op (V))) :
    ∃ (i : Iᵒᵖ) (b : F.obj.obj (op ((D).obj i))), chartSection (S) F (terminalStageChart K f i) b = z := by
  classical
  let g := Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))
  have : IsAffineHom (S) := MorphismProperty.pullback_snd g f (inferInstanceAs (IsAffineHom (Spec.map _)))
  have : CompactSpace (V).left := QuasiCompact.compactSpace_of_compactSpace (S)
  obtain ⟨n,W,aff,h,cov,loc⟩ := chartSection_finite_cover (S) F (V) z
  choose U affU k a loc using loc
  obtain ⟨i,models⟩ := stageFamily_chartModels K f U W k
  choose N u d hd using models
  let T := (D).obj i
  let q := stageProjection K f i
  have qs : Surjective q := geometricFibreCone_surjective K f i
  let wq := stageProjection_over K f i
  let m := stageSectionMap (S) T q F wq
  let gN (j : Fin n) := toBase (N j)
  have cover : Sieve.ofArrows N gN ∈ T.left.smallEtaleTopology (baseObject T.left) := by
    apply (covering_iff _).mpr
    intro x
    obtain ⟨y,hy⟩ := q.surjective x
    obtain ⟨j,w,hw⟩ := cov y
    have dproj : (d j).hom.left ≫ pullback.snd (N j).hom q = (W j).hom := MorphismProperty.Over.w (d j).hom
    have p := congrArg (fun l : ((etaleBaseChange q).obj (N j)).left ⟶ T.left ↦ l ((d j).hom.left w))
      (pullback.condition (f := (N j).hom) (g := q))
    have hhom : (h j).left = (W j).hom := congrArg (fun t ↦ t.left) (eq_toBase (h j))
    refine ⟨_,gN j,pullback.fst (N j).hom q ((d j).hom.left w),Sieve.ofArrows_mk N gN j,?_⟩
    exact p.trans ((congrArg q ((congrArg (fun l : (W j).left ⟶ Y ↦ l w) dproj).trans (hhom ▸ hw))).trans hy)
  let z' := (G).obj.map (toBase ((etaleBaseChange q).obj (baseObject T.left))).op z
  let b (j : Fin n) := F.obj.map (u j).op (a j)
  obtain ⟨b₀,hb₀⟩ := glue_injective_sections m (stageSectionMap_injective (S) T q wq F qs) gN cover z' b (fun j ↦ by
    let mN := stageChartMap (S) T q wq (N j)
    have eq : (d j).inv ≫ k j = mN ≫ (etaleBaseChange (S)).map (u j) := by
      rw [hd j,Iso.inv_hom_id_assoc]
    have left := ConcreteCategory.congr_hom (chartSection_comp_original (S) F mN (u j)) (a j)
    have right := ConcreteCategory.congr_hom (chartSection_comp_chart (S) F (k j) (d j).inv) (a j)
    have same : ((d j).inv ≫ h j) =
        (etaleBaseChange q).map (gN j) ≫ toBase ((etaleBaseChange q).obj (baseObject T.left)) :=
      (eq_toBase _).trans (eq_toBase _).symm
    change chartSection (S) F mN (F.obj.map (u j).op (a j)) = (G).obj.map ((etaleBaseChange q).map (gN j)).op z'
    refine left.trans ((congrArg (fun v ↦ chartSection (S) F v (a j)) eq.symm).trans
      (right.symm.trans ((congrArg ((G).obj.map (d j).inv.op) (loc j).symm).trans ?_)))
    exact ((G).obj.map_comp_apply (h j).op (d j).inv.op z).symm.trans
      ((congrArg (fun l ↦ (G).obj.map l.op z) same).trans ((G).obj.map_comp_apply _ _ z)))
  let base := baseObject T.left
  let t : T ⟶ (stageSite T).obj base := MorphismProperty.Over.homMk (𝟙 _) (by change 𝟙 _ ≫ 𝟙 _ ≫ _ = _; simp)
  let w : V ⟶ (etaleBaseChange q).obj base := MorphismProperty.Over.homMk
    (pullback.lift q (𝟙 _) (by change q ≫ 𝟙 _ = 𝟙 _ ≫ q; simp)) (pullback.lift_snd ..)
  let mB := stageChartMap (S) T q wq base
  have eq : terminalStageChart K f i ≫ (etaleBaseChange (S)).map t = w ≫ mB := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · change ((terminalStageChart K f i).left ≫ _) ≫ pullback.fst _ _ = (w.left ≫ mB.left) ≫ pullback.fst _ _
      have h₁ : ((etaleBaseChange (S)).map t).left ≫ pullback.fst _ _ = pullback.fst T.hom (S) ≫ t.left := pullback.lift_fst ..
      have h₂ : mB.left ≫ pullback.fst _ _ = pullback.fst base.hom q := pullback.lift_fst ..
      rw [Category.assoc,Category.assoc,h₁,h₂]
      have htf : pullback.fst T.hom (S) ≫ t.left = pullback.fst T.hom (S) := Category.comp_id _
      exact (congrArg ((terminalStageChart K f i).left ≫ ·) htf).trans
        ((terminalStageChart_fst K f i).trans (pullback.lift_fst ..).symm)
    · exact (MorphismProperty.Over.w (terminalStageChart K f i ≫ (etaleBaseChange (S)).map t)).trans
        (MorphismProperty.Over.w (w ≫ mB)).symm
  refine ⟨i,F.obj.map t.op b₀,?_⟩
  have l := ConcreteCategory.congr_hom (chartSection_comp_original (S) F (terminalStageChart K f i) t) b₀
  have r := ConcreteCategory.congr_hom (chartSection_comp_chart (S) F mB w) b₀
  change chartSection (S) F mB b₀ = z' at hb₀
  refine l.trans ((congrArg (fun v ↦ chartSection (S) F v b₀) eq).trans
    (r.symm.trans ((congrArg ((G).obj.map w.op) hb₀).trans ?_)))
  have idw : w ≫ toBase ((etaleBaseChange q).obj base) = 𝟙 (V) := (eq_toBase _).trans (eq_toBase _).symm
  exact ((G).obj.map_comp_apply _ _ z).symm.trans ((congrArg (fun l ↦ (G).obj.map l.op z) idw).trans ((G).obj.map_id_apply _ z))

theorem finiteGaloisSections_surjective [CompactSpace X] : Function.Surjective (finiteGaloisSectionsComparison K f F) := by
  intro z
  obtain ⟨i,b,hb⟩ := finiteGaloisSections_stage_lift K f F z
  exact ⟨colimit.ι ((D).op ⋙ F.obj) (op i) b,(ConcreteCategory.congr_hom (finiteGaloisSectionsComparison_ι K f F i) b).trans hb⟩

/-- Global sections on a quasi-compact geometric scheme are the colimit of finite Galois sections. -/
def finiteGaloisSheafSections [CompactSpace X] : colimit ((D).op ⋙ F.obj) ≅ (G).obj.obj (op (V)) := by
  have := (ConcreteCategory.isIso_iff_bijective (finiteGaloisSectionsComparison K f F)).mpr
    ⟨finiteGaloisSections_injective K f F,finiteGaloisSections_surjective K f F⟩
  exact asIso (finiteGaloisSectionsComparison K f F)
end DimensionGrowth.EtaleField
