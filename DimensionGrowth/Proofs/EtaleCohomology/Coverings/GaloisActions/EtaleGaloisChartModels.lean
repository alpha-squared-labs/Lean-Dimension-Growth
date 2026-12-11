/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisPresheafLimit
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldAffineLimit

/-! Descent of a finite family of affine geometric charts, each with a
specified morphism to the pullback of an affine étale chart over the original
scheme. A single finite Galois extension works for the entire family. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {J : Type} [SmallCategory J] [IsCofiltered J] {α : Type} [Finite α]
  (D : α → J ⥤ Scheme.{0}) (c : ∀ a, Cone (D a)) (hc : ∀ a, IsLimit (c a))
  [ha : ∀ a i, IsAffine ((D a).obj i)] [hm : ∀ a {i j : J} (g : i ⟶ j), IsAffineHom ((D a).map g)]

include hc ha hm in
/-- Finite families over possibly different base diagrams descend at a common index. -/
theorem affineLimit_etaleFamily_descends (W : ∀ a, (c a).pt.Etale) [∀ a, IsAffine (W a).left] :
    ∃ i : J, ∀ a, ∃ (V : ((D a).obj i).Etale) (_ : IsAffine V.left),
      Nonempty ((etaleBaseChange ((c a).π.app i)).obj V ≅ W a) := by
  classical
  let := Fintype.ofFinite α
  choose i V hV e using fun a ↦ affineLimit_etaleObject_descends (hc a) (W a)
  let cone := IsCofiltered.cone (Discrete.functor i)
  let p (a : α) : cone.pt ⟶ i a := cone.π.app ⟨a⟩
  refine ⟨cone.pt,fun a ↦ ?_⟩
  let v := (etaleBaseChange ((D a).map (p a))).obj (V a)
  have : IsAffineHom (pullback.fst (V a).hom ((D a).map (p a))) :=
    MorphismProperty.pullback_fst _ _ (hm a (p a))
  refine ⟨v,@isAffine_of_isAffineHom _ _ _ this (hV a),⟨?_⟩⟩
  let t := MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) ((c a).π.app cone.pt) ((D a).map (p a))
  exact (t.app (V a)).symm ≪≫ (eqToIso (congrArg (fun h ↦ (etaleBaseChange h).obj (V a)) ((c a).w (p a)))) ≪≫ (e a).some

variable (K : Type) [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
local notation "I" => FiniteGaloisIntermediateField K (SeparableClosure K)
local notation "G" => etaleGaloisTower K f
local notation "C" => etaleGaloisCone K f
abbrev chartOverTower (U : X.Etale) : Iᵒᵖ ⥤ Scheme.{0} :=
  ((G) ⋙ Scheme.Etale.forget X) ⋙ Over.pullback U.hom ⋙ Over.forget U.left
def chartOverCone (U : X.Etale) : Cone (chartOverTower K f U) :=
  (Over.pullback U.hom ⋙ Over.forget U.left).mapCone (C)
def chartOverIsLimit (U : X.Etale) : IsLimit (chartOverCone K f U) :=
  isLimitOfPreserves _ (etaleGaloisConeIsLimit K f)

instance chartOverTower_affine (U : X.Etale) [IsAffine U.left] (i : Iᵒᵖ) :
    IsAffine ((chartOverTower K f U).obj i) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap K i.unop))
  have : IsAffineHom ((G).obj i).hom := MorphismProperty.pullback_snd g f (inferInstanceAs (IsAffineHom (Spec.map _)))
  have : IsAffineHom (pullback.snd ((G).obj i).hom U.hom) := MorphismProperty.pullback_snd _ _ this
  exact @isAffine_of_isAffineHom _ _ (pullback.snd ((G).obj i).hom U.hom) this ‹IsAffine U.left›

instance chartOverTower_affineHom (U : X.Etale) {i j : Iᵒᵖ} (a : i ⟶ j) :
    IsAffineHom ((chartOverTower K f U).map a) :=
  MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left U.hom ((Scheme.Etale.forget X).map ((G).map a))).flip
    (geometricFibreTower_affine K f a)

variable (U : α → X.Etale) [∀ a, IsAffine (U a).left]
  (W : α → (geometricFibreCone K f).pt.Etale) [∀ a, IsAffine (W a).left]
  (k : ∀ a, W a ⟶ (etaleBaseChange (etaleGaloisCone K f).pt.hom).obj (U a))

def chartOverObject (a : α) : (chartOverCone K f (U a)).pt.Etale := by
  have : Etale (k a).left := by
    have : Etale ((k a).left ≫ ((etaleBaseChange (C).pt.hom).obj (U a)).hom) := by
      rw [MorphismProperty.Over.w]
      exact (W a).prop
    exact Etale.of_comp (k a).left ((etaleBaseChange (C).pt.hom).obj (U a)).hom
  let e := pullbackSymmetry (U a).hom (C).pt.hom
  exact Scheme.Etale.mk ((k a).left ≫ e.hom)

/-- Both the geometric charts and their maps to the original charts descend at once. -/
theorem chartOverFamily_descends : ∃ i : Iᵒᵖ, ∀ a,
    ∃ (V : ((chartOverTower K f (U a)).obj i).Etale) (_ : IsAffine V.left),
      Nonempty ((etaleBaseChange ((chartOverCone K f (U a)).π.app i)).obj V ≅ chartOverObject K f U W k a) := by
  have (a : α) : IsAffine (chartOverObject K f U W k a).left := inferInstanceAs (IsAffine (W a).left)
  exact affineLimit_etaleFamily_descends _ _ (fun a ↦ chartOverIsLimit K f (U a)) (chartOverObject K f U W k)
end DimensionGrowth.EtaleField
