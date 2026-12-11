/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLimitChartSections
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictCechModel

/-! Positive Čech exactness of inverse images of injectives on cofiltered limits of affine étale charts. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCech
open DimensionGrowth.EtaleField DimensionGrowth.EtaleCompactSections HomologicalComplex TauCeti.CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X : Scheme.{0}}
def exchangeCharts (U V : X.Etale) : pairedChart U V ≅ pairedChart V U where
  hom := pairedLift (pairedSecond U V) (pairedFirst U V)
  inv := pairedLift (pairedSecond V U) (pairedFirst V U)
  hom_inv_id := by apply paired_ext <;> simp
  inv_hom_id := by apply paired_ext <;> simp

variable {J : Type} [SmallCategory J] [IsCofiltered J] (D : J ⥤ X.Etale)
    (c : Cone (D ⋙ Scheme.Etale.forget X)) {R : Type} [CommRing R]
    (I : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "M" => ModuleCat.{0} R
local notation "s" => c.pt.hom
def limitChartStageEval (j : Jᵒᵖ) :
    limitChartPresheaf I D ⋙ (evaluation _ M).obj j ≅
      (etaleBaseChange (D.obj j.unop).hom).op ⋙ ((chartRestriction R (D.obj j.unop)).obj I).obj := by
  let T := D.obj j.unop
  refine NatIso.ofComponents (fun U ↦ I.obj.mapIso (exchangeCharts U.unop T).op) ?_
  intro U V x
  change I.obj.map (pairedMap (𝟙 T) x.unop).op ≫ I.obj.map (exchangeCharts V.unop T).hom.op =
    I.obj.map (exchangeCharts U.unop T).hom.op ≫ I.obj.map ((stageSite T).map ((etaleBaseChange T.hom).map x.unop)).op
  rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp]
  apply congrArg (fun m : pairedChart V.unop T ⟶ pairedChart T U.unop ↦ I.obj.map m.op)
  apply paired_ext
  · simp only [Category.assoc,pairedMap_first,Category.comp_id,exchangeCharts,pairedLift_first]
    exact MorphismProperty.Over.Hom.ext (pullback.lift_snd ..).symm
  · simp only [Category.assoc,pairedMap_second,exchangeCharts,pairedLift_second,pairedLift_second_assoc]
    exact MorphismProperty.Over.Hom.ext (pullback.lift_fst ..).symm

/-- For a family pulled back from the affine base, the Čech complex is exact in positive degrees by filtered colimits. -/
theorem etaleLimit_fixedCech_exact [IsAffine X] (lim : IsLimit c) [aff : ∀ j, IsAffine (D.obj j).left]
    [Injective I] {α : Type} [Finite α] (U : α → X.Etale) [∀ a, IsAffine (U a).left] (n : ℕ) :
    ((cechComplexFunctor (fun a ↦ (etaleBaseChange (s)).obj (U a))).obj ((arithmeticPullback (s) M).obj I).obj).ExactAt (n+1) := by
  let P := limitChartPresheaf I D
  have onStage (j : Jᵒᵖ) : ((cechComplexFunctor U).obj (P ⋙ (evaluation _ M).obj j)).ExactAt (n+1) := by
    let T := D.obj j.unop
    let e := ((sheafToPresheaf _ _).mapIso ((chartRestrictionIso R T).app I))
    have exactStage := etaleStage_exact T I (fun a ↦ (etaleBaseChange T.hom).obj (U a)) n
    have hp := (Functor.exactAt_cechComplexFunctor_obj_comp_iff (etaleBaseChange T.hom) U
      ((arithmeticPullback T.hom M).obj I).obj (fun _ _ ↦ inferInstance) (n+1)).2 exactStage
    let iso := limitChartStageEval D I j ≪≫ (Functor.isoWhiskerLeft (etaleBaseChange T.hom).op e.symm)
    exact (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).mapIso iso).hom _).2 hp
  let h := limitChartPresheafComparison I D c
  have ex := filteredCech_exact U P (n+1) onStage
  have iAff (m : ℕ) (a : Fin (m+1) → α) : IsAffine (∏ᶜ fun t ↦ U (a t)).left :=
    affine_etale_finProduct _ _ (fun _ ↦ inferInstance)
  have (m : ℕ) (a : Fin (m+1) → α) : IsIso (h.app (op (∏ᶜ fun t ↦ U (a t)))) :=
    limitChartSectionMap_isIso I D c _ lim
  have (m : ℕ) : IsIso (((cechComplexFunctor U).map h).f m) := by
    rw [cechComplexFunctor_map_f]
    exact Pi.map_isIso _
  have : IsIso ((cechComplexFunctor U).map h) := HomologicalComplex.Hom.isIso_of_components _
  have hz := (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).map h) (n+1)).1 ex
  exact (Functor.exactAt_cechComplexFunctor_obj_comp_iff (etaleBaseChange (s)) U
    ((arithmeticPullback (s) M).obj I).obj (fun _ _ ↦ inferInstance) _).1 hz
/-- Positive Čech cohomology vanishes for every finite family of affine charts on the limit. -/
theorem etaleLimit_cech_exact (lim : IsLimit c) [aff : ∀ j, IsAffine (D.obj j).left]
    [Injective I] {α : Type} [Finite α] (W : α → c.pt.left.Etale) [∀ a, IsAffine (W a).left] (n : ℕ) :
    ((cechComplexFunctor W).obj ((arithmeticPullback (s) M).obj I).obj).ExactAt (n+1) := by
  obtain ⟨i,N,hN,inj,⟨e⟩⟩ := etaleLimit_injectiveCechModel D c lim I W
  have := aff i
  have (j : Over i) : IsAffine ((etaleStageSlice D i).obj j).left := aff j.left
  exact (exactAt_iff_of_quasiIsoAt e.hom _).2
    (etaleLimit_fixedCech_exact (etaleStageSlice D i) (etaleStageSliceCone D c i) _ (etaleStageSliceIsLimit D c i lim) N n)

/-- Inverse image along an affine étale limit carries injectives to sheaves
acyclic for every finite affine Čech test on every affine test chart. -/
theorem etaleLimit_injective_affineCechAcyclic (lim : IsLimit c) [aff : ∀ j, IsAffine (D.obj j).left]
    [Injective I] : affineCechAcyclic R ((arithmeticPullback (s) M).obj I) := by
  intro T _ α _ U _ n
  let E := (D ⋙ Scheme.Etale.forget X) ⋙ Over.forget X
  let C := (Over.forget X).mapCone c
  have : ∀ j : J, IsAffine (E.obj j) := aff
  obtain ⟨i,V,hV,⟨e⟩⟩ := affineLimit_etaleObject_descends (isLimitOfPreserves (Over.forget X) lim) T
  let q := (c.π.app i).left
  let W := (etaleBaseChange q).obj V
  let q' := e.inv.left ≫ pullback.fst V.hom q
  let N := (stageSite (D.obj i)).obj V
  let P := (chartRestriction R N).obj I
  have : Injective P := Injective.of_iso ((chartRestrictionIso R N).app I) (injective_etaleStage N I)
  let D₁ := etaleStageSlice D i
  let C₁ := etaleStageSliceCone D c i
  let D₂ := D₁ ⋙ etaleBaseChange V.hom
  let C₂ := limitChartSectionCone D₁ C₁ V
  let tip : Over.mk q' ≅ C₂.pt := Over.isoMk ((Scheme.Etale.forget _ ⋙ Over.forget _).mapIso e.symm) rfl
  let C₃ := C₂.extend tip.hom
  have lim₃ : IsLimit C₃ := IsLimit.extendIso tip.hom (limitChartSectionConeIsLimit D₁ C₁ V (etaleStageSliceIsLimit D c i lim))
  have aff₂ (j : Over i) : IsAffine (D₂.obj j).left := by
    have := aff i
    have : IsAffine (D₁.obj j).left := aff j.left
    have : IsAffine ((𝟭 Scheme).obj V.left) := hV
    change IsAffine (pullback (show (D₁.obj j).left ⟶ (D.obj i).left from (D₁.obj j).hom) (show V.left ⟶ (D.obj i).left from V.hom))
    infer_instance
  have w : q' ≫ N.hom = T.hom ≫ (s) := by
    have leg : q ≫ (D.obj i).hom = (s) := Over.w (c.π.app i)
    have ew : e.inv.left ≫ pullback.snd V.hom q = T.hom := MorphismProperty.Over.w e.inv
    change (e.inv.left ≫ pullback.fst V.hom q) ≫ V.hom ≫ (D.obj i).hom = _
    rw [Category.assoc,← Category.assoc (pullback.fst _ _),pullback.condition,Category.assoc,leg,← Category.assoc,ew]
  let z := chartRestrictionSquareIso (s) I N T q' w
  exact (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).mapIso ((sheafToPresheaf _ _).mapIso z)).hom _).1
    (etaleLimit_cech_exact D₂ C₃ P lim₃ U n)
end DimensionGrowth.EtaleCech
