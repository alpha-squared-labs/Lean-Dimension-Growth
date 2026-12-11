/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteCompactification
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeometricCharacter

/-! Base change of the integral sign sheaf along a homomorphism of affine
coordinate rings. The square-root chart comparison intertwines the involutions,
hence transports the image of one minus the deck map before inverting two. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth.KummerSign
open EllipticHalving EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  (u : A) (v : B) (eq : algebraMap A B u = v)
local notation "T" => baseChartRingMap (coverBaseChange u v eq)

theorem coverBase_root : T (AdjoinRoot.root (equation u)) = AdjoinRoot.root (equation v) := by
  unfold coverBaseChange
  apply adjoinChartEquiv_root

theorem coverBase_conjugation :
    (conjugation v).toRingHom.comp (T) = (T).comp (conjugation u).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change conjugation v (T (algebraMap A (Cover u) a)) = T (conjugation u (algebraMap A (Cover u) a))
    rw [(conjugation u).commutes,baseChartRingMap_algebraMap,(conjugation v).commutes]
  · change conjugation v (T (AdjoinRoot.root (equation u))) = T (conjugation u (AdjoinRoot.root (equation u)))
    rw [coverBase_root,conjugation_root,conjugation_root,map_neg,coverBase_root]

variable (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale B (Cover v))
local notation "φ" => Spec.algebraMap A B
local notation "V" => siteObject u et
local notation "W" => siteObject v et'

def baseSiteIso : (etaleBaseChange (φ)).obj V ≅ W := AffineEtaleStalk.etaleChartBaseIso et et' (coverBaseChange u v eq)

theorem baseSiteIso_deck :
    (etaleBaseChange (φ)).map (deck u et) ≫ (baseSiteIso u v eq et et').hom =
      (baseSiteIso u v eq et et').hom ≫ deck v et' := by
  let e := baseSiteIso u v eq et et'
  apply (cancel_mono e.inv).mp
  apply MorphismProperty.Over.Hom.ext
  let pb := AffineEtaleStalk.etaleChartBasePullback (coverBaseChange u v eq)
  let d := Spec.map (CommRingCat.ofHom (conjugation v).toRingHom)
  let c := Spec.map (CommRingCat.ofHom (conjugation u).toRingHom)
  let t := Spec.map (CommRingCat.ofHom T)
  change (_ ≫ pb.isoPullback.inv) ≫ pb.isoPullback.hom = (pb.isoPullback.inv ≫ d) ≫ pb.isoPullback.hom
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have fst : pb.isoPullback.hom ≫ pullback.fst (V).hom (φ) = t := pb.isoPullback_hom_fst
  have fst' : pb.isoPullback.inv ≫ t = pullback.fst (V).hom (φ) := pb.isoPullback_inv_fst
  have snd : pb.isoPullback.hom ≫ pullback.snd (V).hom (φ) = (W).hom := pb.isoPullback_hom_snd
  have snd' : pb.isoPullback.inv ≫ (W).hom = pullback.snd (V).hom (φ) := pb.isoPullback_inv_snd
  have comm : d ≫ t = t ≫ c := (Spec.map_comp ..).symm.trans
    ((congrArg Spec.map (CommRingCat.hom_ext (coverBase_conjugation u v eq))).trans (Spec.map_comp ..))
  apply pullback.hom_ext
  · change _ = ((pb.isoPullback.inv ≫ d) ≫ pb.isoPullback.hom) ≫ pullback.fst (V).hom (φ)
    rw [Category.assoc,fst,Category.assoc,comm,← Category.assoc,fst']
    exact pullback.lift_fst ..
  · change _ = ((pb.isoPullback.inv ≫ d) ≫ pb.isoPullback.hom) ≫ pullback.snd (V).hom (φ)
    have over : d ≫ (W).hom = (W).hom := MorphismProperty.Over.w (deck v et')
    rw [Category.assoc,snd,Category.assoc,over,snd']
    exact pullback.lift_snd ..

variable (R : Type) [CommRing R]
local notation "sh" X:arg => presheafToSheaf (Scheme.smallEtaleTopology X) (ModuleCat.{0} R)
local notation "perm" X:arg => ArtinSchreierTwist.freeSections R X ⋙ sh X
local notation "X₀" => Spec (.of B)
local notation "Y₀" => Spec (.of A)
local notation "pb" => arithmeticPullback (φ) (ModuleCat.{0} R)
local notation "L" => sh Y₀ ⋙ pb

/-- Pullback of the integral sign summand, including at dyadic coefficient levels. -/
@[no_expose] def signSheaf_baseChange :
    (pb).obj (signSheaf u et R) ≅ signSheaf v et' R := by
  have : PreservesFiniteLimits (pb) := ArtinSchreierTwist.arithmeticModulePullback_finiteLimits (φ) R
  have : (pb).Additive := (pb).additive_of_preserves_binary_products
  let b := baseSiteIso u v eq et et'
  let h := ArtinSchreierTwist.permutationArithmeticIso (φ) R
  let e := h.app V ≪≫ (perm X₀).mapIso b
  have square : (L).map ((ArtinSchreierTwist.freeSections R Y₀).map (deck u et)) ≫ e.hom =
      e.hom ≫ (sh X₀).map ((ArtinSchreierTwist.freeSections R X₀).map (deck v et')) := by
    change (perm Y₀ ⋙ pb).map _ ≫ h.hom.app V ≫ (perm X₀).map b.hom =
      (h.hom.app V ≫ (perm X₀).map b.hom) ≫ (perm X₀).map (deck v et')
    rw [← Category.assoc,h.hom.naturality,Category.assoc,Category.assoc]
    exact congrArg (h.hom.app V ≫ ·) (((perm X₀).map_comp _ b.hom).symm.trans
      (((perm X₀).congr_map (baseSiteIso_deck u v eq et et')).trans ((perm X₀).map_comp b.hom _)))
  have norm : e.hom ≫ (sh X₀).map (signNorm v et' R) = (L).map (signNorm u et R) ≫ e.hom := by
    simp only [signNorm,Functor.map_sub,Preadditive.comp_sub,Preadditive.sub_comp,square]
    rw [(sh X₀).map_id,(L).map_id]
    exact congrArg₂ (· - ·) ((Category.comp_id e.hom).trans (Category.id_comp e.hom).symm) rfl
  exact (PreservesImage.iso (L) (signNorm u et R)).symm ≪≫
    (im (C := Sheaf (X₀).smallEtaleTopology (ModuleCat.{0} R))).mapIso (Arrow.isoMk' _ _ e e norm) ≪≫
    PreservesImage.iso (sh X₀) (signNorm v et' R)

end DimensionGrowth.KummerSign
