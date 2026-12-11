/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSimultaneousPermutation
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticDeckCohomology
import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCharacterGenerator

/-! In the product identification of the two étale torsors, the arithmetic
deck operator translates the additive root by the negative group coordinate
and acts on the quadratic root by the specified sign. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist EllipticHalving
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] (r s : R)
local notation "T" => ArtinSchreierTwist.Cover k r
local notation "A" => deckPairRing k r s
local notation "Q" => KummerSign.Cover s
local notation "ko" => AdjoinRoot.of (KummerSign.equation s)
local notation "ad" => algebraMap (T) (A)
local notation "inc" => algebraMap R (A)
local notation "liftQ" => baseChartRingMap (KummerSign.coverBaseChange (B := (T)) s (algebraMap R (T) s) rfl)
local notation "δ" t:arg => arithmeticDeckOperator r s t

omit [Field k] [Algebra k R] in
private theorem quadraticProjection_root :
    (liftQ) (AdjoinRoot.root (KummerSign.equation s)) = DeckPair.square k r s := by
  unfold KummerSign.coverBaseChange
  exact adjoinChartEquiv_root ..

omit [Field k] [Algebra k R] in
private theorem quadraticProjection_base (x : R) : (liftQ) ((ko) x) = (inc) x :=
  (baseChartRingMap_algebraMap _ x).trans (IsScalarTower.algebraMap_apply R (T) (A) x).symm

theorem productDeck_additive (g : PhaseDeck k) :
    (δ g).toRingHom.comp (ad) = (ad).comp (deck k r (-g.1.toAdd)).val := by
  let D := deck k r (-g.1.toAdd)
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro x
    change (δ g) ((inc) x) = (ad) (D.val (algebraMap R (T) x))
    rw [(δ g).commutes,show D.val (algebraMap R (T) x) = algebraMap R (T) x from DFunLike.congr_fun D.property x]
    exact IsScalarTower.algebraMap_apply R (T) (A) x
  · change (δ g) (DeckPair.additive k r s) = (ad) (D.val (generator k r))
    rw [arithmeticDeckOperator_additive,deck_generator,map_add,map_neg,sub_eq_add_neg]
    rw [map_neg,IsScalarTower.algebraMap_apply k R (T),← IsScalarTower.algebraMap_apply R (T) (A)]
    rfl

def productDeck_quadratic (g : PhaseDeck k) : (Q) →ₐ[R] (Q) :=
  if finTwoEquiv g.2.toAdd then KummerSign.conjugation s else AlgHom.id R (Q)

theorem productDeck_square (g : PhaseDeck k) :
    (δ g).toRingHom.comp (liftQ) = (liftQ).comp (productDeck_quadratic (s := s) g).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro x
    change (δ g) ((liftQ) ((ko) x)) = (liftQ) ((productDeck_quadratic (s := s) g) ((ko) x))
    have comm := (productDeck_quadratic (s := s) g).commutes x
    exact ((congrArg (δ g) (quadraticProjection_base r s x)).trans ((δ g).commutes x)).trans
      (((congrArg (liftQ) comm).trans (quadraticProjection_base r s x)).symm)
  · change (δ g) ((liftQ) (AdjoinRoot.root _)) = (liftQ) ((productDeck_quadratic (s := s) g) (AdjoinRoot.root _))
    rw [quadraticProjection_root,arithmeticDeckOperator_square]
    cases eq : finTwoEquiv g.2.toAdd <;>
      simp [productDeck_quadratic,arithmeticSign,eq,KummerSign.conjugation_root]
    · exact (quadraticProjection_root r s).symm
    · exact ((map_neg (liftQ) _).trans (congrArg Neg.neg (quadraticProjection_root r s))).symm

section Site
variable [Nontrivial R] (unit : IsUnit s) (two : IsUnit (2 : R))
local notation "etT" => (finiteEtale_fibre k R r).1
local notation "etQ" => (KummerSign.cover_finiteEtale s unit two).1
local notation "etA" => (unitDeckCover_etaleBasis k r s unit two).1
local notation "AS" => ArtinSchreierTwist.siteObject k r (etT)
local notation "KU" => KummerSign.siteObject s (etQ)
local notation "TA" => AffineEtaleStalk.siteObject R (A) (etA)
local notation "e" => deckPairEtaleProduct (k := k) r s unit two
local notation "fst" => (prod.fst : (AS) ⨯ (KU) ⟶ (AS))
local notation "snd" => (prod.snd : (AS) ⨯ (KU) ⟶ (KU))
local notation "α" g:arg => AffineEtaleStalk.siteMap (etA) (etA) (arithmeticDeckOperator r s g)
local notation "xDeck" g:arg => siteDeck k r (etT) (-(g : PhaseDeck k).1.toAdd)
local notation "yDeck" g:arg => AffineEtaleStalk.siteMap (etQ) (etQ) (productDeck_quadratic (s := s) g)

private theorem deckPairEtaleProduct_projections :
    (e).hom.left ≫ (fst).left = Spec.map (CommRingCat.ofHom (ad)) ∧
      (e).hom.left ≫ (snd).left = Spec.map (CommRingCat.ofHom (liftQ)) := by
  let eqv := KummerSign.coverBaseChange (B := (T)) s (algebraMap R (T) s) rfl
  let h := (AffineEtaleStalk.etaleChartBasePullback eqv).flip
  let p := EtaleCompactSections.coverProduct_isPullback (AS) (KU)
  exact ⟨h.isoIsPullback_hom_fst _ _ p,h.isoIsPullback_hom_snd _ _ p⟩

/-- The isomorphism of actual étale objects intertwines the arithmetic
operator with inverse additive translation and the indicated square sign. -/
theorem deckPairEtaleProduct_action (g : PhaseDeck k) :
    (α g) ≫ (e).hom = (e).hom ≫ prod.map (xDeck g) (yDeck g) := by
  obtain ⟨p,q⟩ := deckPairEtaleProduct_projections (k := k) r s unit two
  apply prod.hom_ext
  · simp only [Category.assoc,prod.map_fst]
    apply MorphismProperty.Over.Hom.ext
    change (α g).left ≫ (e).hom.left ≫ (fst).left = (e).hom.left ≫ (fst).left ≫ (xDeck g).left
    rw [p,← Category.assoc,p]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (productDeck_additive r s g))
  · simp only [Category.assoc,prod.map_snd]
    apply MorphismProperty.Over.Hom.ext
    change (α g).left ≫ (e).hom.left ≫ (snd).left = (e).hom.left ≫ (snd).left ≫ (yDeck g).left
    rw [q,← Category.assoc,q]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (productDeck_square r s g))

private theorem siteDeck_mul (g h : PhaseDeck k) : (α g) ≫ (α h) = (α (g*h)) := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg (fun f : (A) →ₐ[R] (A) ↦ Spec.map (CommRingCat.ofHom f.toRingHom))
    ((arithmeticDeckAction r s).map_mul g h).symm

private theorem siteDeck_one : (α (1 : PhaseDeck k)) = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ = 𝟙 _
  rw [← Spec.map_id]
  exact congrArg (fun f : (A) →ₐ[R] (A) ↦ Spec.map (CommRingCat.ofHom f.toRingHom))
    (arithmeticDeckAction r s).map_one

def arithmeticDeckSiteIso (g : PhaseDeck k) : (TA) ≅ (TA) where
  hom := α g
  inv := α g⁻¹
  hom_inv_id := by rw [siteDeck_mul r s unit two,mul_inv_cancel,siteDeck_one r s unit two]
  inv_hom_id := by rw [siteDeck_mul r s unit two,inv_mul_cancel,siteDeck_one r s unit two]

open EtaleCompactSections MonoidalCategory
attribute [local instance] Sheaf.monoidalCategory
variable (Λ : Type) [CommRing Λ]
local notation "P" => freeSections Λ (Spec (.of R)) ⋙ presheafToSheaf (Spec (.of R)).smallEtaleTopology (ModuleCat.{0} Λ)

/-- Under the tensor/direct-image comparison the two coordinate operations
are exactly inverse pullback along the scheme automorphism induced by the
arithmetic deck operator. This holds over each coefficient ring. -/
theorem deckPairTensorDirectImage_arithmetic (g : PhaseDeck k) :
    let iso := arithmeticDeckSiteIso r s unit two g
    let cmp := (deckPairTensorDirectImage (k := k) r s unit two Λ).hom
    ((P).map (xDeck g) ⊗ₘ (P).map (yDeck g)) ≫ cmp =
      cmp ≫ schemeConstantDeck (TA) Λ (coverDeckSchemeIso (TA) iso.symm) (MorphismProperty.Over.w iso.inv) :=
  deckPairTensorDirectImage_deck r s unit two Λ (xDeck g) (yDeck g) (arithmeticDeckSiteIso r s unit two g)
    (deckPairEtaleProduct_action r s unit two g)

end Site
end DimensionGrowth.Deligne
