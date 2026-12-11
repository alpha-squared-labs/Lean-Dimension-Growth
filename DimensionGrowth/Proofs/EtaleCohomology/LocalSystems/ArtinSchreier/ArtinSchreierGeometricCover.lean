/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionLinearBaseExtension
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleCharacter

/-! Extension of the ground algebra of the Artin–Schreier cover while
keeping the additive group and its order fixed. The canonical chart
comparison commutes with all the original deck translations. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped Classical TensorProduct
namespace DimensionGrowth.ArtinSchreierTwist
open EllipticHalving AffineEtaleStalk EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A S : Type} [Field k] [Fintype k] [CommRing A] [CommRing S] [Algebra A S]
  (r : A) (s : S) (hs : algebraMap A S r = s)
local notation "φ" => algebraMap A S
local notation "P" => equation k r
local notation "Q" => equation k s
local notation "B" => Cover k r
local notation "C" => Cover k s
local notation "right" => Algebra.TensorProduct.rid A S S

include hs in
omit [Field k] in
theorem equation_baseChart : (P).map (baseChartRingMap right) = Q := by
  have eq : baseChartRingMap right = φ := RingHom.ext fun a ↦ baseChartRingMap_algebraMap right a
  simp only [eq, equation, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_add, Polynomial.map_C, hs]

def coverBaseChart : S ⊗[A] B ≃ₐ[S] C :=
  adjoinChartEquiv right P Q (equation_baseChart (k := k) r s hs)
local notation "T" => baseChartRingMap (coverBaseChart (k := k) r s hs)

omit [Field k] in
theorem coverBaseChart_generator : T (generator k r) = generator k s :=
  adjoinChartEquiv_root ..

omit [Field k] in
theorem coverBaseChart_coefficient (a : A) : T (AdjoinRoot.of P a) = AdjoinRoot.of Q (φ a) :=
  baseChartRingMap_algebraMap _ _

variable [Algebra k A] [Algebra k S]
  (over : ∀ a : k, algebraMap A S (algebraMap k A a) = algebraMap k S a)
include over in
theorem coverBaseChart_deck (a : k) :
    (deck k s a).val.comp T = (T).comp (deck k r a).val := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro x
    change (deck k s a).val (T (AdjoinRoot.of P x)) = T ((deck k r a).val (AdjoinRoot.of P x))
    have h₁ : (deck k r a).val (AdjoinRoot.of P x) = AdjoinRoot.of P x :=
      DFunLike.congr_fun (deck k r a).property x
    rw [h₁,coverBaseChart_coefficient]
    exact DFunLike.congr_fun (deck k s a).property (φ x)
  · change (deck k s a).val (T (generator k r)) = T ((deck k r a).val (generator k r))
    rw [coverBaseChart_generator,deck_generator,deck_generator,map_add,coverBaseChart_generator]
    exact congrArg (generator k s + ·) (((congrArg (AdjoinRoot.of Q) (over a)).symm).trans
      (coverBaseChart_coefficient r s hs (algebraMap k A a)).symm)

variable (et : Algebra.Etale A (Cover k r)) (et' : Algebra.Etale S (Cover k s))
local notation "π₀" => Spec.map (CommRingCat.ofHom φ)
local notation "u" => etaleBaseChange π₀
local notation "V" => siteObject k r et
local notation "W" => siteObject k s et'

/-- Isomorphism of the geometric small-site cover with the base change
of the arithmetic cover, with the original constant field as deck group. -/
def coverBaseSiteIso : (u).obj V ≅ W :=
  etaleChartBaseIso et et' (coverBaseChart r s hs)
local notation "e₀" => coverBaseSiteIso r s hs et et'

include over in
theorem coverBaseSiteIso_deck (a : k) :
    (u).map (siteDeck k r et a) ≫ (e₀).hom = (e₀).hom ≫ siteDeck k s et' a := by
  apply (cancel_mono (e₀).inv).mp
  apply MorphismProperty.Over.Hom.ext
  let pb := etaleChartBasePullback (coverBaseChart (k := k) r s hs)
  change (_ ≫ pb.isoPullback.inv) ≫ pb.isoPullback.hom =
    (pb.isoPullback.inv ≫ Spec.map (CommRingCat.ofHom (deck k s a).val)) ≫ pb.isoPullback.hom
  rw [Category.assoc, Iso.inv_hom_id,Category.comp_id]
  let v := Spec.map (CommRingCat.ofHom T)
  let d := Spec.map (CommRingCat.ofHom (deck k s a).val)
  let b := Spec.map (CommRingCat.ofHom (deck k r a).val)
  have hf : pb.isoPullback.hom ≫ pullback.fst (V).hom π₀ = v := pb.isoPullback_hom_fst
  have hfi : pb.isoPullback.inv ≫ v = pullback.fst (V).hom π₀ := pb.isoPullback_inv_fst
  have ht : pb.isoPullback.hom ≫ pullback.snd (V).hom π₀ = (W).hom := pb.isoPullback_hom_snd
  have hti : pb.isoPullback.inv ≫ (W).hom = pullback.snd (V).hom π₀ := pb.isoPullback_inv_snd
  have nat : d ≫ v = v ≫ b := (Spec.map_comp ..).symm.trans
    ((congrArg Spec.map (CommRingCat.hom_ext (coverBaseChart_deck r s hs over a))).trans (Spec.map_comp ..))
  apply pullback.hom_ext
  · change _ = ((pb.isoPullback.inv ≫ d) ≫ pb.isoPullback.hom) ≫ pullback.fst (V).hom π₀
    rw [Category.assoc,hf,Category.assoc,nat,← Category.assoc,hfi]
    exact pullback.lift_fst ..
  · change _ = ((pb.isoPullback.inv ≫ d) ≫ pb.isoPullback.hom) ≫ pullback.snd (V).hom π₀
    have w : d ≫ (W).hom = (W).hom := MorphismProperty.Over.w (siteDeck k s et' a)
    rw [Category.assoc,ht,Category.assoc,w,hti]
    exact pullback.lift_snd ..

end DimensionGrowth.ArtinSchreierTwist

namespace DimensionGrowth.FixedSquareEllipticOpen
open ArtinSchreierTwist EtaleCompactSections
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local notation "A" => FixedSquareEllipticOpen.Ring m d e
local notation "S" => FixedSquareEllipticOpen.Ring (inc m) (inc d) (inc e)
local notation "r" => parameter m d e
local notation "s" => parameter (inc m) (inc d) (inc e)
local notation "ρ" => geometricParameterRingMap m d e
local notation "π₀" => pencilOpenProjection m d e
local notation "V" => ArtinSchreierTwist.siteObject k r (parameterCover_etale_over k m d e)
local notation "W" => ArtinSchreierTwist.siteObject k s (parameterCover_etale_over k (inc m) (inc d) (inc e))

omit [Fintype k] in
theorem geometricParameterRingMap_parameter : ρ r = s :=
  (DFunLike.congr_fun (geometricParameterRingMap_comp m d e) X).trans
    (congrArg (algebraMap κ[X] S) (Polynomial.map_X _))

variable [NeZero (2:k)] [NeZero (3:k)]
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩

/-- The same torsor on both discriminant opens, over the original
additive group even after extending the constants to their closure. -/
def geometricArtinSchreierCoverIso : (etaleBaseChange π₀).obj V ≅ W :=
  letI := (ρ).toAlgebra
  coverBaseSiteIso r s (geometricParameterRingMap_parameter m d e) _ _

theorem geometricArtinSchreierCoverIso_deck (a : k) :
    (etaleBaseChange π₀).map (siteDeck k r _ a) ≫ (geometricArtinSchreierCoverIso m d e).hom =
      (geometricArtinSchreierCoverIso m d e).hom ≫ siteDeck k s _ a := by
  let := (ρ).toAlgebra
  apply coverBaseSiteIso_deck
  intro x
  exact (DFunLike.congr_fun (geometricParameterRingMap_comp m d e) (Polynomial.C x)).trans
    (congrArg (algebraMap κ[X] S) (Polynomial.map_C ..))

end DimensionGrowth.FixedSquareEllipticOpen
