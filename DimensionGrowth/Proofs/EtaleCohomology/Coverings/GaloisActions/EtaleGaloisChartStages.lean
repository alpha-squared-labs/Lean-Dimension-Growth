/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisChartGluing
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisSectionContinuity
/-! The finite Galois sections on products of an arithmetic étale chart
with a finite field stage. The morphism to the geometric chart commutes
with both change of chart and field inclusion. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} {U V U' V' W : X.Etale}
def pairedLift (a : W ⟶ U) (b : W ⟶ V) : W ⟶ pairedChart U V :=
  let p := pullback.lift (f := U.hom) (g := V.hom) a.left b.left
    ((MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm)
  MorphismProperty.Over.homMk p (by
    change p ≫ pullback.snd U.hom V.hom ≫ V.hom = _
    rw [← Category.assoc, show p ≫ pullback.snd U.hom V.hom = b.left from pullback.lift_snd ..]
    exact MorphismProperty.Over.w b)
@[reassoc (attr := simp)] theorem pairedLift_first (a : W ⟶ U) (b : W ⟶ V) :
    pairedLift a b ≫ pairedFirst U V = a := MorphismProperty.Over.Hom.ext (pullback.lift_fst ..)
@[reassoc (attr := simp)] theorem pairedLift_second (a : W ⟶ U) (b : W ⟶ V) :
    pairedLift a b ≫ pairedSecond U V = b := MorphismProperty.Over.Hom.ext (pullback.lift_snd ..)
theorem paired_ext {a b : W ⟶ pairedChart U V}
    (p : a ≫ pairedFirst U V = b ≫ pairedFirst U V) (r : a ≫ pairedSecond U V = b ≫ pairedSecond U V) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  exact pullback.hom_ext (congrArg (fun t : W ⟶ U ↦ t.left) p) (congrArg (fun t : W ⟶ V ↦ t.left) r)
def pairedMap (a : U ⟶ U') (b : V ⟶ V') : pairedChart U V ⟶ pairedChart U' V' :=
  pairedLift (pairedFirst _ _ ≫ a) (pairedSecond _ _ ≫ b)
@[reassoc (attr := simp)] theorem pairedMap_first (a : U ⟶ U') (b : V ⟶ V') :
    pairedMap a b ≫ pairedFirst _ _ = pairedFirst _ _ ≫ a := pairedLift_first ..
@[reassoc (attr := simp)] theorem pairedMap_second (a : U ⟶ U') (b : V ⟶ V') :
    pairedMap a b ≫ pairedSecond _ _ = pairedSecond _ _ ≫ b := pairedLift_second ..
variable {U'' V'' : X.Etale}
@[simp] theorem pairedMap_id (U V : X.Etale) : pairedMap (𝟙 U) (𝟙 V) = 𝟙 _ := by apply paired_ext <;> simp
theorem pairedMap_comp (a : U ⟶ U') (b : V ⟶ V') (c : U' ⟶ U'') (d : V' ⟶ V'') :
    pairedMap a b ≫ pairedMap c d = pairedMap (a ≫ c) (b ≫ d) := by apply paired_ext <;> simp
def pairedRight (U : X.Etale) : X.Etale ⥤ X.Etale where
  obj V := pairedChart U V
  map g := pairedMap (𝟙 U) g
  map_id _ := pairedMap_id _ _
  map_comp g h := by rw [pairedMap_comp,Category.id_comp]

variable (s : Y ⟶ X) {P : Y.Etale}
theorem pulledPair_ext {a b : P ⟶ (etaleBaseChange s).obj (pairedChart U V)}
    (h₁ : a ≫ (etaleBaseChange s).map (pairedFirst U V) = b ≫ (etaleBaseChange s).map (pairedFirst U V))
    (h₂ : a ≫ (etaleBaseChange s).map (pairedSecond U V) = b ≫ (etaleBaseChange s).map (pairedSecond U V)) :
    a = b := by
  have hh : chartMap s P a = chartMap s P b := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact congrArg (fun t ↦ t.left) ((chartMap_comp s P a (pairedFirst _ _)).symm.trans
        ((congrArg (chartMap s P) h₁).trans (chartMap_comp s P b (pairedFirst _ _))))
    · exact congrArg (fun t ↦ t.left) ((chartMap_comp s P a (pairedSecond _ _)).symm.trans
        ((congrArg (chartMap s P) h₂).trans (chartMap_comp s P b (pairedSecond _ _))))
  exact (chartLift_map s P a).symm.trans ((congrArg (chartLift s P) hh).trans (chartLift_map s P b))

section Galois
variable (K : Type) [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
local notation "Yg" => (geometricFibreCone K f).pt
local notation "sg" => (etaleGaloisCone K f).pt.hom
local notation "Bg" => etaleBaseChange (sg)
local notation "Dg" => etaleGaloisTower K f
local notation "Idx" => FiniteGaloisIntermediateField K (SeparableClosure K)
theorem terminalStageChart_w {i j : Idxᵒᵖ} (g : i ⟶ j) :
    terminalStageChart K f i ≫ (Bg).map ((Dg).map g) = terminalStageChart K f j := by
  let H := kanStages (Dg) (etaleGaloisCone K f) (sg) (baseObject (Yg)) (terminalChartIso K f)
  exact congrArg Quiver.Hom.unop (CostructuredArrow.w (H.map g.op))
def chartInStagePair (U : X.Etale) (i : Idxᵒᵖ) : (Bg).obj U ⟶ (Bg).obj (pairedChart U ((Dg).obj i)) :=
  pairChartLift (sg) (𝟙 ((Bg).obj U)) (toBase ((Bg).obj U) ≫ terminalStageChart K f i)
theorem chartInStagePair_first (U : X.Etale) (i : Idxᵒᵖ) :
    chartInStagePair K f U i ≫ (Bg).map (pairedFirst U ((Dg).obj i)) = 𝟙 _ :=
  pairChartLift_first _ _ _

theorem chartInStagePair_second (U : X.Etale) (i : Idxᵒᵖ) :
    chartInStagePair K f U i ≫ (Bg).map (pairedSecond U ((Dg).obj i)) =
      toBase ((Bg).obj U) ≫ terminalStageChart K f i := pairChartLift_second _ _ _

/-- The section comparison uses the same geometric point at every Galois stage. -/
theorem chartInStagePair_w {U V : X.Etale} (a : U ⟶ V) {i j : Idxᵒᵖ} (g : i ⟶ j) :
    chartInStagePair K f U i ≫ (Bg).map (pairedMap a ((Dg).map g)) =
      (Bg).map a ≫ chartInStagePair K f V j := by
  apply pulledPair_ext (sg)
  · have m := ((Bg).map_comp (pairedMap a ((Dg).map g)) (pairedFirst V ((Dg).obj j))).symm.trans
        ((congrArg (Bg).map (pairedMap_first a ((Dg).map g))).trans ((Bg).map_comp _ _))
    simp only [Category.assoc, m, chartInStagePair_first, Category.comp_id]
    rw [← Category.assoc, chartInStagePair_first, Category.id_comp]
  · have m := ((Bg).map_comp (pairedMap a ((Dg).map g)) (pairedSecond V ((Dg).obj j))).symm.trans
        ((congrArg (Bg).map (pairedMap_second a ((Dg).map g))).trans ((Bg).map_comp _ _))
    simp only [Category.assoc, m, chartInStagePair_second]
    rw [← Category.assoc, chartInStagePair_second, Category.assoc, terminalStageChart_w, ← Category.assoc]
    rw [show (Bg).map a ≫ toBase ((Bg).obj V) = toBase ((Bg).obj U) from eq_toBase _]
end Galois
section Galois
variable (K : Type) [Field K] {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of K))
  {Λ : Type} [CommRing Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
  (V : X.Etale) [IsAffine V.left]
local notation "Dg" => etaleGaloisTower K f
local notation "sg" => (etaleGaloisCone K f).pt.hom
local notation "Bg" => etaleBaseChange (sg)
local notation "GY" => (arithmeticPullback (sg) (ModuleCat.{0} Λ)).obj F
local notation "Idx" => FiniteGaloisIntermediateField K (SeparableClosure K)

/-- On an affine arithmetic chart, any section of the geometric inverse
image descends on that same chart after one finite Galois extension. -/
theorem geometricChart_stage_lift (z : (GY).obj.obj (op ((Bg).obj V))) :
    ∃ (i : Idxᵒᵖ) (b : F.obj.obj (op ((stageSite ((Dg).obj i)).obj ((etaleBaseChange ((Dg).obj i).hom).obj V)))),
      let T := (Dg).obj i
      let q := stageProjection K f i
      let eq := stageProjection_over K f i
      chartSection (sg) F ((modelChartIso (sg) T q eq V).inv ≫
        stageChartMap (sg) T q eq ((etaleBaseChange T.hom).obj V)) b = z := by
  let Z := (Bg).obj V
  let raw := Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))
  have : IsAffineHom (sg) := MorphismProperty.pullback_snd raw f (inferInstanceAs (IsAffineHom (Spec.map _)))
  have : IsAffineHom (pullback.fst V.hom (sg)) := MorphismProperty.pullback_fst _ _ ‹IsAffineHom (sg)›
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace (show Z.left ⟶ V.left from pullback.fst V.hom (sg))
  obtain ⟨n,W,aff,h,cov,loc⟩ := chartSection_finite_cover (sg) F Z z
  choose U affU k a spec using loc
  let UV (j : Fin n) := pairedChart (U j) V
  have (j : Fin n) : IsAffine (UV j).left := pairedChart_affine (U j) V
  let l (j : Fin n) := pairChartLift (sg) (k j) (h j)
  obtain ⟨i,models⟩ := stageFamily_chartModels K f UV W l
  choose N p d hp using models
  let T := (Dg).obj i
  let q := stageProjection K f i
  let eq := stageProjection_over K f i
  let m (j : Fin n) := stageChartMap (sg) T q eq (N j)
  let u (j : Fin n) := p j ≫ pairedFirst (U j) V
  let v (j : Fin n) := p j ≫ pairedSecond (U j) V
  let g (j : Fin n) := toModel T (v j)
  let e := modelChartIso (sg) T q eq V
  have fac {target : X.Etale} (j : Fin n) (a : UV j ⟶ target) :
      l j ≫ (Bg).map a = (d j).hom ≫ m j ≫ (Bg).map (p j ≫ a) := by
    rw [hp j,Functor.map_comp]
    simp only [Category.assoc]
    rfl
  obtain ⟨b,hb⟩ := glueChartModels (sg) T q eq F (geometricFibreCone_surjective K f i)
    ((etaleBaseChange T.hom).obj V) e z W h cov U k a spec N u g d (fun j ↦
      (pairChartLift_first (sg) (k j) (h j)).symm.trans (fac j (pairedFirst (U j) V))) (fun j ↦ by
      have hv := (pairChartLift_second (sg) (k j) (h j)).symm.trans (fac j (pairedSecond (U j) V))
      exact hv.trans (congrArg ((d j).hom ≫ ·) (toModel_geometric (sg) T q eq (v j)).symm))
  exact ⟨i,b,hb⟩
end Galois
end DimensionGrowth.EtaleField
