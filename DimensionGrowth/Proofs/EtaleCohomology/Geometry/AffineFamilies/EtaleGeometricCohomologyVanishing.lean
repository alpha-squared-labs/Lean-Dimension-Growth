/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricAffineChart
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineCechAcyclic
/-! On every affine étale chart of a geometric fibre, the pullback of an
injective sheaf is Čech-acyclic. Its positive derived sections therefore vanish. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleField
namespace DimensionGrowth.EtaleCech
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of K))
  {R : Type} [CommRing R] (I : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) [Injective I]

/-- Descend the chart and its structural morphism to a finite Galois layer. -/
theorem geometricFibre_affineCechAcyclic : affineCechAcyclic R
    ((arithmeticPullback (etaleGaloisCone K f).pt.hom (ModuleCat R)).obj I) := by
  classical
  intro T _ α _ U _ n
  obtain ⟨i,V,aff,e,w⟩ := geometricChart_overFiniteField K f T
  let N := (stageSite ((etaleGaloisTower K f).obj i)).obj V
  let g := V.hom ≫ stageGround K i.unop f
  let p := (etaleGaloisCone i.unop g).pt.hom
  let s := (etaleGaloisCone K f).pt.hom
  let F := (arithmeticPullback N.hom (ModuleCat.{0} R)).obj I
  have : Injective F := injective_etaleStage N I
  let W (a : α) := (openSite e.hom).obj (U a)
  have (a : α) : IsAffine (W a).left := inferInstanceAs (IsAffine (U a).left)
  have : IsAffine ((𝟭 Scheme).obj V.left) := aff
  have hz := geometricFibreCech_exact i.unop g F W n
  have hb := isoBaseChangeCech_exact e W ((arithmeticPullback p (ModuleCat R)).obj F) (n+1) hz
  let adj : openSite e.hom ⊣ etaleBaseChange e.hom :=
    MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ e.hom (inferInstance : Etale e.hom) trivial
  let equiv := CategoryTheory.Equivalence.mk (openSite e.hom) (openSite e.inv)
    (isoSiteRoundTrip e).symm (isoSiteRoundTrip e.symm)
  have : (openSite e.hom).IsEquivalence := equiv.isEquivalence_functor
  let d (a : α) : U a ≅ (etaleBaseChange e.hom).obj (W a) := asIso (adj.unit.app (U a))
  have hb' := exact_of_familyIso d _ (n+1) hb
  have ww : T.hom ≫ s = (e.hom ≫ p) ≫ N.hom := by simpa only [Category.assoc] using w
  let sh := ((chartRestrictionIso R T).app ((arithmeticPullback s (ModuleCat R)).obj I)).symm ≪≫
    (arithmeticPullbackSquare (ModuleCat R) s N.hom T.hom (e.hom ≫ p) ww).app I ≪≫
    (arithmeticPullbackComp (ModuleCat R) e.hom p).app F
  exact (exactAt_iff_of_quasiIsoAt ((cechComplexFunctor U).mapIso ((sheafToPresheaf _ _).mapIso sh)).hom (n+1)).2 hb'

/-- Positive étale cohomology of the geometric pullback of an arithmetic
injective sheaf on an affine scheme over a field. -/
theorem geometricFibreInjective_positiveCohomology (n : ℕ) : IsZero
    ((((sheafSections (geometricFibreCone K f).pt.smallEtaleTopology (ModuleCat R)).obj
      (op (baseObject (geometricFibreCone K f).pt))).rightDerived (n+1)).obj
      ((arithmeticPullback (etaleGaloisCone K f).pt.hom (ModuleCat R)).obj I)) := by
  have : IsAffine (geometricFibreCone K f).pt := by
    change IsAffine (pullback (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) f)
    infer_instance
  have : IsAffine (etaleGaloisCone K f).pt.left := inferInstanceAs (IsAffine (geometricFibreCone K f).pt)
  exact affineCech_positiveCohomology _ (geometricFibre_affineCechAcyclic K f I) n
end DimensionGrowth.EtaleCech
