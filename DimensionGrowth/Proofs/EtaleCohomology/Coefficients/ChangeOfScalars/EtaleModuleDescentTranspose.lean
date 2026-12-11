/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFrobeniusModuleExt
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModulePullbackDeck

/-! Direct-image description of arithmetic module descent.  Transposing
along the two inverse images reduces comparison of Frobenius endomorphisms
to restriction maps on arithmetic étale neighbourhoods. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {T Y : Scheme.{0}} (R : Type) [CommRing R] (π : T ⟶ Y) (g : T ⟶ T)
  (a : T ≅ T) (ha : a.hom ≫ π = π) (e : smallEtaleBaseChange g ≅ etaleBaseChange a.hom)
local notation "M" => ModuleCat.{1} R
local notation "J" => T.smallEtaleTopology
local notation "G" => etaleModuleInverseImageAdj.{0,0} R π
local notation "H" => etaleModuleInverseImageAdj.{0,0} R g
local notation "Q" => (isoRestrictionEquiv a (M)).toAdjunction
local notation "S" => (restrictionSiteAdjunction g a e).sheafPushforwardContinuous (E := M) (J) (J)
local notation "P" => etaleModuleDirectImage.{0,0} R π
local notation "s" => Functor.sheafPushforwardContinuousComp' (deckSiteIso π a.symm (inv_over π a ha))
  (M) Y.smallEtaleTopology (J) (J)
local instance moduleDescentLimits : HasLimitsOfSize.{0,0} M := hasLimitsOfSizeOfUnivLE _

/-- The direct-image comparison adjoint to restriction by the deck
isomorphism, with respect to both descriptions of its inverse image. -/
def moduleDeckDirectImageIso : isoRestriction a.symm (M) ≅ etaleModuleDirectImage.{0,0} R g :=
  (Q).rightAdjointUniq (S)

/-- The map of neighbourhoods inducing the direct-image comparison. -/
def moduleDeckSiteMap (V : T.Etale) :
    (smallEtaleBaseChange g).obj V ⟶ (openSite a.inv).obj V :=
  (isoSiteRoundTrip a).inv.app _ ≫ (openSite a.inv).map ((restrictionSiteAdjunction g a e).counit.app V)

theorem moduleDeckSiteMap_left (V : T.Etale) :
    (moduleDeckSiteMap g a e V).left = (e.hom.app V).left ≫ pullback.fst V.hom a.hom := by
  change (𝟙 _ ≫ 𝟙 _) ≫ ((𝟙 _ ≫ (e.hom.app V).left) ≫ pullback.fst V.hom a.hom) = _
  simp

/-- On sections the direct-image comparison is restriction along the
counit on neighbourhoods, followed by the deck round trip. -/
theorem moduleDeckDirectImageIso_section (W : Sheaf (J) (M)) (V : T.Etale) :
    ((moduleDeckDirectImageIso R g a e).hom.app W).hom.app (op V) =
      W.obj.map (moduleDeckSiteMap g a e V).op := by
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (Q) (S) W
  have h' := ((S).homEquiv _ _).symm_apply_eq.mp h
  change (moduleDeckDirectImageIso R g a e).hom.app W = (S).homEquiv _ _ ((Q).counit.app W) at h'
  rw [h', Adjunction.homEquiv_unit]
  let B := smallEtaleBaseChange g
  let r := isoSiteRoundTrip a
  let k := (restrictionSiteAdjunction g a e).counit.app V
  have hs : ((S).unit.app ((isoRestriction a.symm (M)).obj W)).hom.app (op V) =
      W.obj.map ((openSite a.inv).map k).op := by
    simp [Adjunction.sheafPushforwardContinuous, k]
  change ((S).unit.app ((isoRestriction a.symm (M)).obj W)).hom.app (op V) ≫
    ((Q).counit.app W).hom.app (op (B.obj V)) = _
  rw [hs]
  have hq : ((Q).counit.app W).hom.app (op (B.obj V)) = W.obj.map (r.inv.app (B.obj V)).op := by
    change (𝟙 _ ≫ W.obj.map (r.inv.app (B.obj V)).op) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  rw [hq, ← W.obj.map_comp]
  rfl

private theorem moduleDeckDirectImageIso_transpose {W Z : Sheaf (J) (M)}
    (d : (isoRestriction a (M)).obj W ⟶ Z) :
    (H).homEquiv W Z ((moduleRestrictionIso R g a e).hom.app W ≫ d) =
      (Q).homEquiv W Z d ≫ (moduleDeckDirectImageIso R g a e).hom.app Z := by
  rw [Adjunction.homEquiv_naturality_right, moduleRestrictionIso_transpose,
    Adjunction.homEquiv_unit, Category.assoc]
  let t := (Q).rightAdjointUniq (S)
  change (S).unit.app W ≫ _ = (Q).unit.app W ≫ (isoRestriction a.symm (M)).map d ≫ t.hom.app Z
  symm
  refine (congrArg ((Q).unit.app W ≫ ·) (t.hom.naturality d)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Adjunction.unit_rightAdjointUniq_hom_app (Q) (S) W))

/-- The double adjoint of the geometric restriction followed by module
descent is the arithmetic unit, followed by the two direct-image
comparisons.  This holds for any scheme endomorphism whose pullback
on the site is identified with that of the given deck isomorphism. -/
theorem moduleArithmeticDescent_transpose (F : Sheaf Y.smallEtaleTopology (M)) :
    ((G).comp (H)).homEquiv F _ ((moduleRestrictionIso R g a e).hom.app _ ≫
      (deckArithmeticIso π a ha (M)).hom.app F) =
    (G).unit.app F ≫ (s).inv.app _ ≫
      (P).map ((moduleDeckDirectImageIso R g a e).hom.app ((etaleModuleInverseImage R π).obj F)) := by
  let W := (etaleModuleInverseImage R π).obj F
  let d := (deckArithmeticIso π a ha (M)).hom.app F
  change (G).homEquiv F _ ((H).homEquiv W W ((moduleRestrictionIso R g a e).hom.app W ≫ d)) = _
  rw [moduleDeckDirectImageIso_transpose, Adjunction.homEquiv_naturality_right]
  have h := deckArithmeticIso_transpose π a ha (M) F
  change (G).homEquiv F _ ((Q).homEquiv W W d) = _ at h
  exact (congrArg (· ≫ _) h).trans (Category.assoc _ _ _)

/-- After both transpositions, descent on the arithmetic pullback
is restriction along the deck counit and the projection-preserving
map of the pulled-back arithmetic neighbourhood. -/
theorem moduleArithmeticDescent_section (F : Sheaf Y.smallEtaleTopology (M)) (V : Y.Etale) :
    (((G).comp (H)).homEquiv F _ ((moduleRestrictionIso R g a e).hom.app _ ≫
      (deckArithmeticIso π a ha (M)).hom.app F)).hom.app (op V) =
    ((G).unit.app F).hom.app (op V) ≫ ((etaleModuleInverseImage R π).obj F).obj.map
      (moduleDeckSiteMap g a e ((smallEtaleBaseChange π).obj V) ≫
        (deckNeighbourhood π a.symm (inv_over π a ha) V).hom).op := by
  let W := (etaleModuleInverseImage R π).obj F
  let Z := (smallEtaleBaseChange π).obj V
  rw [moduleArithmeticDescent_transpose]
  change _ ≫ (W.obj.map ((deckNeighbourhood π a.symm (inv_over π a ha) V).hom.op) ≫ 𝟙 _) ≫
    ((moduleDeckDirectImageIso R g a e).hom.app W).hom.app (op Z) = _
  rw [Category.comp_id, moduleDeckDirectImageIso_section, ← W.obj.map_comp]
  rfl

end DimensionGrowth.EtaleSiteComparison
