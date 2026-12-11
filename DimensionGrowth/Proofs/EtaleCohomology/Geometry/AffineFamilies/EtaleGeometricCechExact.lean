/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisCechContinuity
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCechIsoTransport
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisStageClosure
/-! Positive Čech exactness on the geometric fibre for the pullback
of an injective module sheaf. Each finite family of affine étale charts
descends to a common finite Galois extension. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleField
namespace DimensionGrowth.EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of K))
  {R : Type} [CommRing R] (I : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) [Injective I]
  {α : Type} [Finite α] (W : α → (geometricFibreCone K f).pt.Etale) [∀ j, IsAffine (W j).left]

/-- All finite families of affine charts on the geometric fibre have exact
positive Čech terms for an injective sheaf pulled back from the arithmetic site. -/
theorem geometricFibreCech_exact (n : ℕ) :
    ((cechComplexFunctor W).obj ((arithmeticPullback (etaleGaloisCone K f).pt.hom (ModuleCat R)).obj I).obj).ExactAt (n+1) := by
  classical
  let D := geometricFibreTower K f
  let c := geometricFibreCone K f
  let s := (etaleGaloisCone K f).pt.hom
  obtain ⟨i,models⟩ := affineLimit_etaleFamily_descends (fun _ : α ↦ D) (fun _ ↦ c)
    (fun _ ↦ geometricFibreIsLimit K f) W
  choose V aff iso using models
  let L := i.unop
  let T := (etaleGaloisTower K f).obj i
  let q := stageProjection K f i
  let g := stageGround K L f
  let p := (etaleGaloisCone L g).pt.hom
  let e := stageGeometricOver K L f
  have hq : e.hom ≫ p = q := stageGeometricOver_snd K L f
  have hs : q ≫ T.hom = s := stageProjection_over K f i
  let F := (arithmeticPullback T.hom (ModuleCat.{0} R)).obj I
  have : Injective F := injective_etaleStage T I
  have : IsAffine T.left := geometricFibreTower_obj_affine K f i
  have hz := geometricChartCech_exact L g F V n
  have H := isoBaseChangeCech_exact e (fun j ↦ (etaleBaseChange p).obj (V j))
    ((arithmeticPullback p (ModuleCat R)).obj F) (n+1) hz
  let m (j : α) : W j ≅ (etaleBaseChange e.hom).obj ((etaleBaseChange p).obj (V j)) :=
    (iso j).some.symm ≪≫ eqToIso (congrArg (fun r ↦ (etaleBaseChange r).obj (V j)) hq.symm) ≪≫
      (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) e.hom p).app (V j)
  have H' := exact_of_familyIso m _ (n+1) H
  let ec := eqToIso (congrArg (fun r ↦ (arithmeticPullback r (ModuleCat R)).obj I) hs.symm) ≪≫
    (arithmeticPullbackComp (ModuleCat R) q T.hom).app I ≪≫
    eqToIso (congrArg (fun r ↦ (arithmeticPullback r (ModuleCat R)).obj F) hq.symm) ≪≫
    (arithmeticPullbackComp (ModuleCat R) e.hom p).app F
  exact (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor W).mapIso ((sheafToPresheaf _ _).mapIso ec)).hom (n+1)).2 H'
end DimensionGrowth.EtaleCech
