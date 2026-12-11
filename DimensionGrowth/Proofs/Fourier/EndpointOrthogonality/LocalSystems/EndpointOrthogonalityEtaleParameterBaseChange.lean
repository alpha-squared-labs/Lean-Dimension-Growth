/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineRelativeImage
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceCohomology

/-! Localization of compactly supported higher direct images on an étale parameter
scheme. The inverse image to the new base preserves injective resolutions, because
it is restriction to a slice of the original étale site. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify

section
local instance : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
  MorphismProperty.IsMultiplicative.toIsStableUnderComposition
local instance {S T : Scheme.{0}} (g : S ⟶ T) : MorphismProperty.HasPullbacksAlong (@Etale) g where
  hasPullback _ _ := inferInstance
local instance {S T : Scheme.{0}} (g : S ⟶ T) : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) g where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback

variable {S T : Scheme.{0}} (g : S ⟶ T) [Etale g]
private abbrev etaleSiteMap : S.Etale ⥤ T.Etale := MorphismProperty.Over.map ⊤ (inferInstance : Etale g)

private theorem etaleSiteContinuous (W : T.Etale) :
    (MorphismProperty.Over.map ⊤ W.prop).IsContinuous W.left.smallEtaleTopology T.smallEtaleTopology := by
  let e : (ArtinSchreierTwist.sliceEquiv W).inverse ⋙ Over.forget W ≅
      MorphismProperty.Over.map ⊤ W.prop := MorphismProperty.Over.iteratedSliceBackwardCompForgetIso W
  have := Functor.isContinuous_comp (ArtinSchreierTwist.sliceEquiv W).inverse (Over.forget W)
    W.left.smallEtaleTopology (T.smallEtaleTopology.over W) T.smallEtaleTopology
  exact Functor.isContinuous_of_iso e _ _

private instance : (etaleSiteMap g).IsContinuous S.smallEtaleTopology T.smallEtaleTopology :=
  etaleSiteContinuous (Scheme.Etale.mk g)

variable (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
private def etaleRestrictionIso : arithmeticPullback g M ≅
    (etaleSiteMap g).sheafPushforwardContinuous M S.smallEtaleTopology T.smallEtaleTopology := by
  let adj : etaleSiteMap g ⊣ etaleBaseChange g := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ g inferInstance trivial
  exact adj.sheafPullbackIso M _ _

/-- Inverse image along an étale morphism carries an injective module sheaf to an injective sheaf. -/
theorem etalePullback_preservesInjectives : (arithmeticPullback g M).PreservesInjectiveObjects := by
  let W := Scheme.Etale.mk g
  let P := T.smallEtaleTopology.overPullback M W ⋙ (sliceSheafEquiv M W).functor
  have := EtaleSlice.restriction_preservesInjectives W Λ T.smallEtaleTopology
  have : P.PreservesInjectiveObjects := inferInstanceAs
    (T.smallEtaleTopology.overPullback M W ⋙ (sliceSheafEquiv M W).functor).PreservesInjectiveObjects
  constructor
  intro F h
  exact Injective.of_iso ((arithmeticPullbackOverIso M W).app F).symm (P.injective_obj_of_injective h)

variable {U X V Y : Scheme.{0}} {j : U ⟶ X} {i : V ⟶ Y} [Etale j] [Etale i]
  {v : V ⟶ U} {f : Y ⟶ X} (square : IsPullback v i j f)

private def etaleCartesianSiteIso :
    etaleBaseChange v ⋙ etaleSiteMap i ≅ etaleSiteMap j ⋙ etaleBaseChange f := by
  let p := fun (W : U.Etale) ↦ (IsPullback.of_hasPullback W.hom v).paste_vert square
  let e (W : U.Etale) : (etaleBaseChange v ⋙ etaleSiteMap i).obj W ≅
      (etaleSiteMap j ⋙ etaleBaseChange f).obj W :=
    MorphismProperty.Over.isoMk (p W).isoPullback (p W).isoPullback_hom_snd
  refine NatIso.ofComponents (fun W ↦ e W) ?_
  intro W W' h
  apply (Scheme.Etale.forget Y ⋙ Over.forget Y).map_injective
  let a := ((etaleBaseChange v).map h).left
  let b := ((etaleBaseChange f).map ((etaleSiteMap j).map h)).left
  have af : a ≫ pullback.fst W'.hom v = pullback.fst W.hom v ≫ h.left := pullback.lift_fst ..
  have bf : b ≫ pullback.fst (W'.hom ≫ j) f = pullback.fst (W.hom ≫ j) f ≫ h.left := pullback.lift_fst ..
  have a' : a ≫ pullback.snd W'.hom v = pullback.snd W.hom v := pullback.lift_snd ..
  have b' : b ≫ pullback.snd (W'.hom ≫ j) f = pullback.snd (W.hom ≫ j) f := pullback.lift_snd ..
  change a ≫ (p W').isoPullback.hom = (p W).isoPullback.hom ≫ b
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, (p W').isoPullback_hom_fst, af, bf, (p W).isoPullback_hom_fst_assoc]
  · rw [Category.assoc, Category.assoc, (p W').isoPullback_hom_snd, b', (p W).isoPullback_hom_snd,
      ← Category.assoc, a']

/-- The two ordinary direct images agree on every étale neighbourhood of the new base. -/
@[no_expose] def etaleParameterPushIso : EtaleBaseChange.push f Λ ⋙ arithmeticPullback j M ≅
    arithmeticPullback i M ⋙ EtaleBaseChange.push v Λ := by
  letI := Functor.isContinuous_comp (etaleSiteMap j) (etaleBaseChange f)
    U.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology
  let ri := Functor.sheafPushforwardContinuousComp' (etaleCartesianSiteIso square) M
    U.smallEtaleTopology V.smallEtaleTopology Y.smallEtaleTopology
  let rj := Functor.sheafPushforwardContinuousComp (etaleSiteMap j) (etaleBaseChange f) M
    U.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology
  exact Functor.isoWhiskerLeft _ (etaleRestrictionIso j Λ) ≪≫ rj ≪≫ ri.symm ≪≫
    Functor.isoWhiskerRight (etaleRestrictionIso i Λ).symm _

end
end DimensionGrowth.EndpointOrthogonality
