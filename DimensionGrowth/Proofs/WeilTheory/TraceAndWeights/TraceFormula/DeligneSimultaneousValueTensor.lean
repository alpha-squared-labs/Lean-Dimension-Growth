/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneProductSheetValues
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneProductDeckCoordinates

/-! Coordinate factors of the simultaneous cover, functorially in the
coefficient module and the two actual deck maps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist EtaleCompactSections EtaleLinearHom
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] Sheaf.monoidalCategory
section Cover
variable {S : Scheme.{0}} {R : Type} [CommRing R]
local notation "sh" => presheafToSheaf S.smallEtaleTopology (ModuleCat.{0} R)
local notation "Vfun" V:arg => permutationValueSheaf (Λ := R) V

def coverValuesMap {V W : S.Etale} (e : V ⟶ W) : Vfun V ⟶ Vfun W :=
  Functor.whiskerRight (show permutationValuePresheaf (Λ := R) V ⟶ permutationValuePresheaf W from {
    app := fun M ↦ Functor.whiskerRight (shrinkYoneda.{0}.map e) (sheetsWithValues M)
    naturality := fun _ _ u ↦ NatTrans.ext (by
      funext U
      exact ((changeValues u).naturality ((shrinkYoneda.{0}.map e).app U)).symm) }) (sh)

theorem coverValuesMap_id (V : S.Etale) : coverValuesMap (R := R) (𝟙 V) = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  change (sh).map (Functor.whiskerRight (shrinkYoneda.{0}.map (𝟙 V)) (sheetsWithValues M)) = 𝟙 _
  rw [shrinkYoneda.{0}.map_id,Functor.whiskerRight_id',(sh).map_id]

theorem coverValuesMap_comp {V W Z : S.Etale} (f : V ⟶ W) (g : W ⟶ Z) :
    coverValuesMap (R := R) (f ≫ g) = coverValuesMap f ≫ coverValuesMap g := by
  apply NatTrans.ext
  funext M
  change (sh).map (Functor.whiskerRight (shrinkYoneda.{0}.map (f ≫ g)) (sheetsWithValues M)) =
    (sh).map _ ≫ (sh).map _
  rw [Functor.map_comp,Functor.whiskerRight_comp,(sh).map_comp]

def coverValuesFunctor : S.Etale ⥤ ModuleCat.{0} R ⥤ ModSheaf S R where
  obj V := Vfun V
  map f := coverValuesMap f
  map_id := coverValuesMap_id
  map_comp := coverValuesMap_comp

/-- The tensor functor used by the rank construction agrees with tensoring
on the sheaf category, naturally in the first factor. -/
def coefficientTensorSheafIso (G : ModSheaf S R) :
    BettiPhaseGraph.tensorCoefficientRight G ≅ tensorRight G := by
  let q := sheafToPresheaf S.smallEtaleTopology (ModuleCat.{0} R)
  let δ : BettiPhaseGraph.tensorCoefficientRight G ≅ (q ⋙ (sh)) ⋙ tensorRight ((sh).obj G.obj) :=
    NatIso.ofComponents (fun A ↦ (Functor.Monoidal.μIso (sh) A.obj G.obj).symm)
      (fun f ↦ (Functor.OplaxMonoidal.δ_natural_left (sh) f.hom G.obj).symm)
  exact δ ≪≫ Functor.isoWhiskerRight (sheafificationNatIso S.smallEtaleTopology (ModuleCat.{0} R)).symm _ ≪≫
    (curriedTensor _).flip.mapIso (sheafificationIso G).symm

variable (U V : S.Etale)
def productPermutationValuesFunctorIso :
    Vfun (U ⨯ V) ≅ (Vfun U) ⋙ tensorRight (coverPermutationSheaf R V) :=
  NatIso.ofComponents (F := Vfun (U ⨯ V)) (G := (Vfun U) ⋙ tensorRight (coverPermutationSheaf R V))
    (productPermutationValueIso U V) (fun u ↦ by
    change _ = _ ≫ ((permutationValueSheaf U).map u ▷ coverPermutationSheaf R V)
    simpa only [MonoidalCategory.tensorHom_id] using productPermutationValueIso_change U V _ u)

end Cover

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r s : A)
    (unit : IsUnit s) (two : IsUnit (2 : A)) (R : Type) [CommRing R]
local notation "A₁" => siteObject k r (finiteEtale_fibre k A r).1
local notation "A₂" => KummerSign.siteObject s (KummerSign.cover_finiteEtale s unit two).1
local notation "both" => AffineEtaleStalk.siteObject A (deckPairRing k r s) (unitDeckCover_etaleBasis k r s unit two).1
local notation "val" W:arg => permutationValueSheaf (Λ := R) W
local notation "perm₂" => coverPermutationSheaf R (A₂)
local notation "e" => deckPairEtaleProduct (k := k) r s unit two
local notation "fac" => (val (A₁)) ⋙ tensorRight (perm₂)
local notation "mov₁" g:arg => siteDeck k r (finiteEtale_fibre k A r).1 (-(g : PhaseDeck k).1.toAdd)
local notation "mov₂" g:arg => AffineEtaleStalk.siteMap (KummerSign.cover_finiteEtale s unit two).1
  (KummerSign.cover_finiteEtale s unit two).1 (productDeck_quadratic (s := s) g)

/-- The individual sheets of the two-root cover give the two tensor
factors of the geometric character construction. -/
def simultaneousValueTensorIso : val (both) ≅ fac :=
  (coverValuesFunctor (R := R)).mapIso (e) ≪≫ productPermutationValuesFunctorIso (A₁) (A₂)

theorem simultaneousValueTensorIso_deck (g : PhaseDeck k) (M : ModuleCat.{0} R) :
    (permutationValueDeck (both) (arithmeticDeckSiteIso r s unit two g).hom).app M ≫
      (simultaneousValueTensorIso (k := k) r s unit two R).hom.app M =
    (simultaneousValueTensorIso (k := k) r s unit two R).hom.app M ≫
      ((permutationValueDeck (A₁) (mov₁ g)).app M ⊗ₘ
        ((freeSections R (Spec (.of A)) ⋙ presheafToSheaf _ (ModuleCat.{0} R)).map (mov₂ g))) := by
  let C := coverValuesFunctor (S := Spec (.of A)) (R := R)
  let d := (arithmeticDeckSiteIso r s unit two g).hom
  let a := mov₁ g
  let b := mov₂ g
  have h := C.congr_map (deckPairEtaleProduct_action r s unit two g)
  rw [C.map_comp,C.map_comp] at h
  have sq : (C.map d).app M ≫ (C.map (e).hom).app M = (C.map (e).hom).app M ≫ (C.map (prod.map a b)).app M :=
    NatTrans.congr_app h M
  let c := (productPermutationValueIso (A₁) (A₂) M).hom
  change (C.map d).app M ≫ (C.map (e).hom).app M ≫ c =
    ((C.map (e).hom).app M ≫ c) ≫ _
  rw [← Category.assoc,sq,Category.assoc,Category.assoc]
  exact congrArg ((C.map (e).hom).app M ≫ ·) (productPermutationValueIso_deck (A₁) (A₂) M a b)

end DimensionGrowth.Deligne
