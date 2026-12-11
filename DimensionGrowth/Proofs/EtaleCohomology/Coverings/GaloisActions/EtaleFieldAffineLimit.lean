/-
The spreading-out proof for étale ring maps is adapted from
TauCeti/RingTheory/RingHom/Etale.lean.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisTower
public import TauCeti.AlgebraicGeometry.Limits.Affine.SpreadOut
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.Algebra.Category.Ring.Constructions
public import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
/-! Descent of finite affine étale charts, arrows, equalities and covers
along the finite Galois tower of an affine scheme. These are the site
comparisons in Stacks Project, Lemma 59.51.2. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
open scoped TensorProduct
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open RingHom in
local instance etaleSpreads :
    MorphismProperty.PreIndSpreads.{0}
      (toMorphismProperty RingHom.Etale : MorphismProperty CommRingCat.{0}) where
  exists_isPushout {J} _ _ {D} {c} hc {T} f hf := by
    let := f.hom.toAlgebra
    have : Algebra.Etale c.pt T := hf
    obtain ⟨A₀, B₀, _, _, hA₀, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ c.pt T
    have : Algebra.FinitePresentation ℤ A₀ :=
      Algebra.FinitePresentation.of_finiteType.mp ((Subalgebra.fg_iff_finiteType A₀).mp hA₀)
    let α : (Functor.const J).obj (CommRingCat.of (ULift.{0} ℤ)) ⟶ D :=
      { app _ := CommRingCat.isInitial.to _
        naturality _ _ _ := CommRingCat.isInitial.hom_ext _ _ }
    -- The map out of the initial object `ULift ℤ` is the cast `ULift ℤ ≃+* ℤ → A₀`.
    have hfp : (CommRingCat.isInitial.to (CommRingCat.of A₀)).hom.FinitePresentation :=
      (finitePresentation_algebraMap.mpr this).comp
        (FinitePresentation.of_bijective ULift.ringEquiv.bijective)
    -- The inclusion `A₀ → A` factors through a stage `Aᵢ`.
    obtain ⟨i, a, -, ha⟩ := EssFiniteType.exists_eq_comp_ι_app_of_isColimit _ D α _ c hc hfp
      (CommRingCat.ofHom (algebraMap A₀ c.pt)) fun _ ↦ CommRingCat.isInitial.hom_ext _ _
    let : Algebra A₀ (D.obj i) := a.hom.toAlgebra
    -- The outer square `A₀ → A → B`, `A₀ → B₀ → B` is a pushout, through `e`.
    have s : IsPushout (CommRingCat.ofHom (algebraMap A₀ (D.obj i)) ≫ c.ι.app i)
        (CommRingCat.ofHom (algebraMap A₀ B₀)) f
        (CommRingCat.ofHom ((e.symm : c.pt ⊗[A₀] B₀ ≃+* T).toRingHom.comp
          Algebra.TensorProduct.includeRight.toRingHom)) := by
      refine (CommRingCat.isPushout_tensorProduct A₀ c.pt B₀).of_iso (Iso.refl _) (Iso.refl _)
        (Iso.refl _) (e.symm : c.pt ⊗[A₀] B₀ ≃+* T).toCommRingCatIso ?_ ?_ ?_ ?_
      · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        -- `algebraMap A₀ (D.obj i)` is `a` by the choice of the algebra structure.
        exact ha
      · simp
      · -- `algebraMap c.pt T` is `f` by the choice of the algebra structure.
        ext x
        exact e.symm.commutes x
      · simp
    have t := CommRingCat.isPushout_tensorProduct A₀ (D.obj i) B₀
    refine ⟨i, _, _, _, s.of_left' t, ?_⟩
    -- The new leg `Dᵢ → Dᵢ ⊗[A₀] B₀` of the pushout square is the structure map of the
    -- tensor product, up to unfolding `Algebra.TensorProduct.includeLeftRingHom`.
    change RingHom.Etale (algebraMap (D.obj i) (D.obj i ⊗[A₀] B₀))
    rw [etale_algebraMap]
    infer_instance


def jointlyCovers {Y : Scheme.{0}} {α : Type} (V : α → Y.Etale) : Prop :=
  ∀ y : Y, ∃ (a : α) (x : (V a).left), (V a).hom x = y

section AffineLimit

variable {J : Type} [SmallCategory J] [hJ : IsCofiltered J] {D : J ⥤ Scheme.{0}}
  [ha : ∀ i, IsAffine (D.obj i)] {c : Cone D} (hc : IsLimit c)
include hc hJ ha

/-- An affine étale chart over the limit descends to an affine chart at a stage. -/
theorem affineLimit_etaleObject_descends (W : (c).pt.Etale) [IsAffine W.left] :
    ∃ (i : J) (V : ((D).obj i).Etale) (_ : IsAffine V.left),
      Nonempty ((etaleBaseChange ((c).π.app i)).obj V ≅ W) := by
  have : IsAffine ((𝟭 Scheme).obj W.left) := ‹IsAffine W.left›
  obtain ⟨i,Y,hY,g,hg,h,sq⟩ := (D).exists_isPullback_of_hasRingHomProperty_of_isAffine
    (c) hc (@Etale) W.hom W.prop
  let V := Scheme.Etale.mk g
  let sq' := IsPullback.of_hasPullback g ((c).π.app i)
  let e := sq'.isoIsPullback _ _ sq
  exact ⟨i,V,hY,⟨MorphismProperty.Over.isoMk e (sq'.isoIsPullback_hom_snd _ _ sq)⟩⟩

variable [hm : ∀ {i j : J} (g : i ⟶ j), IsAffineHom (D.map g)] [hs : ∀ i, Surjective (c.π.app i)]
include hm hs

/-- A finite affine étale covering over an affine inverse limit descends to a common stage when the cone projections are surjective. -/
theorem affineLimit_etaleCover_descends {α : Type} [Finite α] (W : α → (c).pt.Etale)
    [∀ a, IsAffine (W a).left] (cover : jointlyCovers W) :
    ∃ (i : J) (V : α → ((D).obj i).Etale), (∀ a, IsAffine (V a).left) ∧
      (∀ a, Nonempty ((etaleBaseChange ((c).π.app i)).obj (V a) ≅ W a)) ∧
      jointlyCovers V := by
  classical
  let := Fintype.ofFinite α
  choose i V hV e using fun a ↦ affineLimit_etaleObject_descends hc (W a)
  let cone := IsCofiltered.cone (Discrete.functor i)
  let p (a : α) : cone.pt ⟶ i a := cone.π.app ⟨a⟩
  let v (a : α) := (etaleBaseChange ((D).map (p a))).obj (V a)
  have iso (a : α) : (etaleBaseChange ((c).π.app cone.pt)).obj (v a) ≅ W a := by
    let t := MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤)
      ((c).π.app cone.pt) ((D).map (p a))
    exact (t.app (V a)).symm ≪≫
      (eqToIso (congrArg (fun h ↦ (etaleBaseChange h).obj (V a)) ((c).w (p a)))) ≪≫ (e a).some
  refine ⟨cone.pt,v,fun a ↦ ?_,fun a ↦ ⟨iso a⟩,?_⟩
  · have : IsAffineHom ((D).map (p a)) := inferInstance
    have : IsAffineHom (pullback.fst (V a).hom ((D).map (p a))) :=
      MorphismProperty.pullback_fst _ _ this
    exact @isAffine_of_isAffineHom _ _ (pullback.fst (V a).hom ((D).map (p a))) this (hV a)
  · intro y
    obtain ⟨b,hb⟩ := ((c).π.app cone.pt).surjective y
    obtain ⟨a,x,hx⟩ := cover b
    let w := (iso a).inv.left x
    have eq := congrArg (fun m : (W a).left ⟶ (c).pt ↦ m x) (MorphismProperty.Over.w (iso a).inv)
    have hw : pullback.snd (v a).hom ((c).π.app cone.pt) w = b := eq.trans hx
    refine ⟨a, pullback.fst (v a).hom ((c).π.app cone.pt) w, ?_⟩
    have hp := congrArg (fun m : ((etaleBaseChange (c.π.app cone.pt)).obj (v a)).left ⟶ D.obj cone.pt ↦ m w)
      (pullback.condition (f := (v a).hom) (g := c.π.app cone.pt))
    exact hp.trans ((congrArg (c.π.app cone.pt) hw).trans hb)

end AffineLimit

variable (K : Type) [Field K] {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of K))
local notation "I" => FiniteGaloisIntermediateField K (SeparableClosure K)
local notation "c" => geometricFibreCone K f
local notation "D" => geometricFibreTower K f

/-- An affine étale chart over the limit descends to an affine chart over a finite extension. -/
theorem geometricFibre_etaleObject_descends (W : (c).pt.Etale) [IsAffine W.left] :
    ∃ (i : Iᵒᵖ) (V : ((D).obj i).Etale) (_ : IsAffine V.left),
      Nonempty ((etaleBaseChange ((c).π.app i)).obj V ≅ W) :=
  affineLimit_etaleObject_descends (geometricFibreIsLimit K f) W

/-- A geometric morphism between stage models descends over some larger finite extension. -/
theorem geometricFibre_etaleHom_descends (i : Iᵒᵖ) (A B : ((D).obj i).Etale) [IsAffine A.left]
    (m : (etaleBaseChange ((c).π.app i)).obj A ⟶ (etaleBaseChange ((c).π.app i)).obj B) :
    ∃ (j : Iᵒᵖ) (a : j ⟶ i),
      (c).LiftsAlong ((Scheme.Etale.forget (c).pt).map m) a := by
  let A' := (Scheme.Etale.forget ((D).obj i)).obj A
  let B' := (Scheme.Etale.forget ((D).obj i)).obj B
  have : IsAffine ((Functor.fromPUnit ((D).obj i)).obj A.right) := geometricFibreTower_obj_affine K f i
  have : IsAffine ((𝟭 Scheme).obj A.left) := ‹IsAffine A.left›
  have : IsAffineHom A'.hom := isAffineHom_of_isAffine A.hom
  have : Etale B'.hom := B.prop
  exact (geometricFibreIsLimit K f).exists_overPullback_map_comp_eq (A := A') (B := B') _

/-- Two maps identified over the limit agree at some finite stage. -/
theorem geometricFibre_etaleHom_eq_descends (i : Iᵒᵖ) (A B : ((D).obj i).Etale) [IsAffine A.left]
    (g h : A ⟶ B) (eq : (etaleBaseChange ((c).π.app i)).map g =
                         (etaleBaseChange ((c).π.app i)).map h) :
    ∃ (j : Iᵒᵖ) (a : j ⟶ i), (etaleBaseChange ((D).map a)).map g =
      (etaleBaseChange ((D).map a)).map h := by
  let E := Scheme.Etale.forget ((D).obj i)
  have : IsAffine ((Functor.fromPUnit ((D).obj i)).obj A.right) := geometricFibreTower_obj_affine K f i
  have : IsAffine ((𝟭 Scheme).obj A.left) := ‹IsAffine A.left›
  have : IsAffineHom (E.obj A).hom := isAffineHom_of_isAffine A.hom
  have : Etale (E.obj B).hom := B.prop
  obtain ⟨j,a,w⟩ := (geometricFibreIsLimit K f).exists_overPullback_map_eq_map (E.map g) (E.map h)
    ((Scheme.Etale.forget (c).pt).congr_map eq)
  exact ⟨j,a,(Scheme.Etale.forget ((D).obj j)).map_injective w⟩

/-- A finite affine étale covering of the geometric fibre descends,
with all its members, to a single finite Galois subextension. -/
theorem geometricFibre_etaleCover_descends {α : Type} [Finite α] (W : α → (c).pt.Etale)
    [∀ a, IsAffine (W a).left] (cover : jointlyCovers W) :
    ∃ (i : Iᵒᵖ) (V : α → ((D).obj i).Etale), (∀ a, IsAffine (V a).left) ∧
      (∀ a, Nonempty ((etaleBaseChange ((c).π.app i)).obj (V a) ≅ W a)) ∧
      jointlyCovers V :=
  affineLimit_etaleCover_descends (geometricFibreIsLimit K f) W cover

omit [IsAffine X] in
/-- A finite affine étale covering over an affine test scheme at a specified stage descends to one later stage. -/
theorem geometricFibre_stageCover_descends (i : Iᵒᵖ) {T : Scheme.{0}} [IsAffine T]
    (u : T ⟶ (D).obj i) {α : Type} [Finite α] (W : α → ((c).pullbackOver u).pt.Etale)
    [∀ a, IsAffine (W a).left] (cover : jointlyCovers W) :
    ∃ (j : Over i) (V : α → (((D).pullbackOver u).obj j).Etale), (∀ a, IsAffine (V a).left) ∧
      (∀ a, Nonempty ((etaleBaseChange (((c).pullbackOver u).π.app j)).obj (V a) ≅ W a)) ∧
      jointlyCovers V := by
  have (j : Over i) : IsAffine (((D).pullbackOver u).obj j) := by
    have : IsAffineHom (pullback.snd ((D).map j.hom) u) :=
      MorphismProperty.pullback_snd _ _ (geometricFibreTower_affine K f j.hom)
    exact isAffine_of_isAffineHom (pullback.snd ((D).map j.hom) u)
  have (j : Over i) : Surjective (((c).pullbackOver u).π.app j) := by
    let w := ((c).pullbackOverIso j.hom u).hom
    let π := ((c).pullbackOver u).π.app j
    have eq : w ≫ π = pullback.snd ((c).π.app j.left) (pullback.fst ((D).map j.hom) u) :=
      (c).pullbackOverIso_hom_pullbackMap j.hom u
    have : Surjective (w ≫ π) := eq ▸ MorphismProperty.pullback_snd _ _ (geometricFibreCone_surjective K f j.left)
    exact ⟨Function.Surjective.of_comp ((w ≫ π).surjective)⟩
  exact affineLimit_etaleCover_descends ((geometricFibreIsLimit K f).pullbackOver u) W cover

end DimensionGrowth.EtaleField
