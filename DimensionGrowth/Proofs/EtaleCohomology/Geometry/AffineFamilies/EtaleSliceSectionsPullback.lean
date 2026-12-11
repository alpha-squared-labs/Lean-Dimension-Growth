/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDerivedSectionResolutions
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyMilnorCohomology
import all DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationSchemeDirectImage
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitSectionsEvaluation
import all DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionsBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceCohomology
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyMilnorCohomology

/-! Restriction of ordinary sections to an étale object in the slice model. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleSlice
open EtaleCompactSections EtaleBaseChange DimensionGrowth.ArtinSchreierTwist
attribute [local instance] sliceDense sliceSheafify
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {S : Scheme.{0}} (V : S.Etale)
local notation "M" => ModuleCat.{0} R
local notation "Z" => baseObject V.left
local notation "B" => baseObject S
local notation "W" => ((sliceEquiv V).inverse.obj (Z)).left
local instance etaleSliceComposition : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
  MorphismProperty.IsMultiplicative.toIsStableUnderComposition
local instance etaleSlicePullbacks {X Y : Scheme.{0}} (g : X ⟶ Y) : MorphismProperty.HasPullbacksAlong (@Etale) g where
  hasPullback _ _ := inferInstance
local instance etaleSliceBaseChange {X Y : Scheme.{0}} (g : X ⟶ Y) : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale) g where
  of_isPullback := MorphismProperty.IsStableUnderBaseChange.of_isPullback

/-- Under the canonical comparison with slice restriction, pulling a terminal
section back to an étale scheme is evaluation at that étale object. -/
theorem ordinarySections_toSlice (F : Sheaf S.smallEtaleTopology M) :
    (ordinarySectionsPullback V.hom).app F ≫ ((arithmeticPullbackOverIso M V).hom.app F).hom.app (op Z) =
      F.obj.map (toBase W).op := by
  let u : V.left.Etale ⥤ S.Etale := MorphismProperty.Over.map ⊤ V.prop
  let e : (sliceEquiv V).inverse ⋙ Over.forget V ≅ u := MorphismProperty.Over.iteratedSliceBackwardCompForgetIso V
  let adj : u ⊣ etaleBaseChange V.hom := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ V.hom V.prop trivial
  have : u.IsContinuous V.left.smallEtaleTopology S.smallEtaleTopology := by
    have := Functor.isContinuous_comp (sliceEquiv V).inverse (Over.forget V) V.left.smallEtaleTopology
      (S.smallEtaleTopology.over V) S.smallEtaleTopology
    exact Functor.isContinuous_of_iso e _ _
  let g := (terminalEtalePullback V.hom).inv
  let iso := adj.sheafPullbackIso M V.left.smallEtaleTopology S.smallEtaleTopology
  let tr := Functor.sheafPushforwardContinuousComp' e M V.left.smallEtaleTopology
    (S.smallEtaleTopology.over V) S.smallEtaleTopology
  let b := (smallEtaleModuleAdjunction V.hom R).unit.app F
  change (b.hom.app (op B) ≫ ((arithmeticPullback V.hom M).obj F).obj.map g.op) ≫ ((iso.hom.app F).hom.app (op Z) ≫ (tr.inv.app F).hom.app (op Z)) = _
  have nat := (iso.hom.app F).hom.naturality g.op
  change ((arithmeticPullback V.hom M).obj F).obj.map g.op ≫ (iso.hom.app F).hom.app (op Z) =
    (iso.hom.app F).hom.app _ ≫ F.obj.map (u.map g).op at nat
  rw [Category.assoc, ← Category.assoc _ ((iso.hom.app F).hom.app (op Z)), nat, Category.assoc, ← Category.assoc (b.hom.app (op B))]
  have unit := congrArg (fun k ↦ k.hom.app (op B)) (adj.unit_sheafPullbackIso_hom_app M V.left.smallEtaleTopology S.smallEtaleTopology F)
  change b.hom.app (op B) ≫ (iso.hom.app F).hom.app _ = _ at unit
  refine (congrArg (· ≫ F.obj.map (u.map g).op ≫ (tr.inv.app F).hom.app (op Z)) unit).trans ?_
  change F.obj.map (adj.counit.app B).op ≫ F.obj.map (u.map g).op ≫ F.obj.map (e.hom.app Z).op = _
  rw [← F.obj.map_comp, ← F.obj.map_comp]
  exact congrArg F.obj.map (congrArg Quiver.Hom.op (eq_toBase _))

end DimensionGrowth.EtaleSlice

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
namespace DimensionGrowth.EtaleSlice
open EtaleBaseChange EtaleCompactSections EtaleNearbyCycles EtaleBaseChange.DerivedComparison ArtinSchreierTwist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] sliceDense sliceSheafify
variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (v : Y ≅ X)
local notation "M" => ModuleCat.{0} R
local notation "objV" => Scheme.Etale.mk v.hom
local notation "P" => X.smallEtaleTopology.overPullback M (objV) ⋙ (sliceSheafEquiv M (objV)).functor
local notation "Γ" T:arg => (sheafSections (Scheme.smallEtaleTopology T) M).obj (op (baseObject T))
local notation "ΓV" => (sheafSections X.smallEtaleTopology M).obj (op objV)
local notation "W" => ((sliceEquiv (objV)).inverse.obj (baseObject Y)).left
local instance sliceRestrictionAdditive : (P).Additive := ⟨rfl⟩
local instance sliceRestrictionFiniteLimits : PreservesFiniteLimits (P) := by
  have : PreservesLimitsOfSize.{0,0} (sliceSheafEquiv M (objV)).functor :=
    (sliceSheafEquiv M (objV)).symm.toAdjunction.rightAdjoint_preservesLimits
  infer_instance
local instance sliceRestrictionFiniteColimits : PreservesFiniteColimits (P) := by
  have : PreservesColimitsOfSize.{0,0} (X.smallEtaleTopology.overPullback M objV) :=
    (coverRestrictionAdjunction M objV).leftAdjoint_preservesColimits
  infer_instance
private def sliceOrdinarySections : Γ X ⟶ (P) ⋙ Γ Y :=
  (sheafSections X.smallEtaleTopology M).map (toBase W).op

private theorem isoSections_slice_derived (F : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    (globalSectionsIsoPullbackNat (R := R) v q).hom.app F =
      (deriveSquare (V := 𝟭 M) (U := P) ((Γ X).rightUnitor.hom ≫ sliceOrdinarySections v) q).app F ≫
        ((Γ Y).rightDerived q).map ((arithmeticPullbackOverIso M objV).inv.app F) := by
  have : (X.smallEtaleTopology.overPullback M objV).PreservesInjectiveObjects :=
    restriction_preservesInjectives objV R X.smallEtaleTopology
  let I := InjectiveResolution.of F
  let J : InjectiveResolution ((P).obj F) :=
    { cocomplex := ((P).mapHomologicalComplex _).obj I.cocomplex
      injective n := (P).injective_obj (I.cocomplex.X n)
      ι := (singleMapHomologicalComplex (P) _ _).inv.app F ≫ ((P).mapHomologicalComplex _).map I.ι }
  let φ : ((P).mapHomologicalComplex _).obj I.cocomplex ⟶ J.cocomplex := 𝟙 _
  have hφ : (P).map (I.ι.f 0) ≫ φ.f 0 = J.ι.f 0 := by simp [φ,J]
  rw [deriveSquare_on_resolutions (P) (Γ X) (Γ Y) (sliceOrdinarySections v) F I J φ hφ]
  let d : objV ≅ baseObject X := MorphismProperty.Over.isoMk v (Category.comp_id _)
  let e : W ≅ objV := MorphismProperty.Over.isoMk (Iso.refl _) rfl
  let t := (sheafSections X.smallEtaleTopology M).map d.hom.op
  let s := (sheafSections X.smallEtaleTopology M).map e.hom.op
  change (NatTrans.rightDerived t q).app F ≫
    ((I.isoRightDerivedObj (ΓV) q).hom ≫ homologyMap ((s.mapHomologicalComplex (.up ℕ)).app I.cocomplex) q ≫
      (J.isoRightDerivedObj (Γ Y) q).inv) ≫ _ = _
  rw [InjectiveResolution.rightDerived_app_eq t I]
  have h : (sliceOrdinarySections (R := R) v) = t ≫ s := by
    change _ = (sheafSections _ M).map _ ≫ (sheafSections _ M).map _
    rw [← Functor.map_comp]
    exact congrArg _ (congrArg Quiver.Hom.op (eq_toBase (e.hom ≫ d.hom))).symm
  rw [h]
  simp [φ, Category.assoc, HomologicalComplex.homologyMap_comp]
  iterate 2 apply congrArg (_ ≫ ·)
  have hId := homologyMap_id (((Γ Y).mapHomologicalComplex (.up ℕ)).obj J.cocomplex) q
  exact ((congrArg (· ≫ _) hId).trans (Category.id_comp _)).symm

attribute [local instance] pullback_finiteLimits

/-- Along a scheme isomorphism the comparison used to transport geometric-fibre
cohomology is the ordinary derived pullback, in every degree. -/
theorem globalSectionsIso_eq_derivedPullback (F : Sheaf X.smallEtaleTopology M) (q : ℕ) :
    (globalSectionsIsoPullbackNat (R := R) v q).hom.app F = derivedSectionsPullback v.hom F q := by
  rw [isoSections_slice_derived]
  let d := arithmeticPullbackOverIso M objV
  let a := (Γ X).rightUnitor.hom ≫ sliceOrdinarySections (R := R) v
  have eq : TwoSquare.whiskerLeft a d.inv = (Γ X).rightUnitor.hom ≫ ordinarySectionsPullback v.hom := by
    ext G : 2
    change (𝟙 _ ≫ (sliceOrdinarySections v).app G) ≫ (Γ Y).map (d.inv.app G) =
      𝟙 _ ≫ (ordinarySectionsPullback v.hom).app G
    simp only [Category.id_comp]
    apply (cancel_mono ((Γ Y).map (d.hom.app G))).mp
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    exact ((congrArg ((sliceOrdinarySections (R := R) v).app G ≫ ·) ((Γ Y).map_id ((P).obj G))).trans (Category.comp_id _)).trans (ordinarySections_toSlice objV G).symm
  exact (deriveSquare_whiskerLeft a d.inv F q).symm.trans (congrArg (fun α ↦ (deriveSquare α q).app F) eq)
end DimensionGrowth.EtaleSlice
