/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module
public import StacksFrontier.AlgebraicGeometry.Perfect.AffinePullbackComparisonOnComplexes

/-!
# The composition cocycle of the affine comparison square

For ring maps `g : R ⟶ S` and `h : S ⟶ T`, the affine comparison square
`AlgebraicGeometry.StandardModel.affinePullbackComparison` of Stacks 08DW is compatible with
composition: around `Spec T ⟶ Spec S ⟶ Spec R`, the comparison for `g` pulled back along
`Spec h`, followed by the comparison for `h` and the composition isomorphism of derived
extension of scalars, is the composition isomorphism of Stacks 0D5S followed by the comparison
for `g ≫ h`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction
open CochainComplex.DerivedExtensionScalars
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open Stacks.DerivedPullback.Composition

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.StandardModel

section Cocycle

variable {R S T : CommRingCat.{u}} (g : R ⟶ S) (h : S ⟶ T)

/-- On a complex `N`, `fcomp g h` followed by `pcoc` for `Spec.map (g ≫ h)` equals the composite
of the comparisons `pcoc` for `Spec.map g` and `Spec.map h` followed by the image of
`pbcomp g h N`. -/
theorem fcomp_fac (N : CochainComplex (Spec R).Modules ℤ) :
    fcomp g h (DerivedCategory.Q.obj N) ≫ pcoc (Spec.map (g ≫ h)) N =
      (dpb (Spec.map h)).map (pcoc (Spec.map g) N) ≫
        pcoc (Spec.map h) (((Scheme.Modules.pullback (Spec.map g)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj N) ≫
        DerivedCategory.Q.map (pbcomp g h N) :=
  schemePullbackFactor_pcoc (Spec.map h) (Spec.map g) (Spec.map (g ≫ h)) (Spec.map_comp g h).symm N

/-- The isomorphisms `tpc` are compatible with composition: `pbcomp g h` followed by `tpc (g ≫ h)`
equals the pullback of `tpc g` followed by `tpc h` and the sheafification of `escomp g h`. -/
theorem tpc_comp (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    pbcomp g h (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        tpc (g ≫ h) P =
      ((Scheme.Modules.pullback (Spec.map h)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (tpc g P) ≫
        tpc h (((ModuleCat.extendScalars.{u, u, u} g.hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≫
        ((tilde.functor T).mapHomologicalComplex (ComplexShape.up ℤ)).map (escomp g h P) := by
  rw [pbcomp, schemeComplexPullbackFactor, Category.assoc]
  exact tildePullbackComplexIso_comp g h P _

/-- Naturality of the affine comparison `cmp h` in the derived-category object. -/
theorem cmp_naturality {X Y : DerivedCategory (ModuleCat.{u} S)} (γ : X ⟶ Y) :
    cmp h X ≫ (tilde.functor T).mapDerivedCategory.map
        ((totalDerivedExtensionScalars.{u, u, u} h.hom).functor.map γ) =
      (dpb (Spec.map h)).map ((tilde.functor S).mapDerivedCategory.map γ) ≫ cmp h Y :=
  ((affinePullbackComparison S T h).hom.naturality γ).symm

/-- Naturality of the composition isomorphism `fcomp g h` in the derived-category object. -/
theorem fcomp_naturality {X Y : DerivedCategory (Spec R).Modules} (φ : X ⟶ Y) :
    fcomp g h X ≫ (dpb (Spec.map (g ≫ h))).map φ =
      (dpb (Spec.map h)).map ((dpb (Spec.map g)).map φ) ≫ fcomp g h Y :=
  schemePullbackFactor_naturality (Spec.map h) (Spec.map g) (Spec.map (g ≫ h))
    (Spec.map_comp g h).symm φ

/-- Naturality of `tildeFactor T` in the complex. -/
theorem tildeFactor_naturality {P P' : CochainComplex (ModuleCat.{u} T) ℤ} (ι : P ⟶ P') :
    (tilde.functor T).mapDerivedCategory.map (DerivedCategory.Q.map ι) ≫ tildeFactor T P' =
      tildeFactor T P ≫
        DerivedCategory.Q.map
          (((tilde.functor T).mapHomologicalComplex (ComplexShape.up ℤ)).map ι) :=
  (tilde.functor T).mapDerivedCategoryFactors.hom.naturality ι

/-- Naturality of the comparison `pcoc f` in the complex. -/
theorem pcoc_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) {N N' : CochainComplex Y.Modules ℤ}
    (φ : N ⟶ N') :
    (dpb f).map (DerivedCategory.Q.map φ) ≫ pcoc f N' =
      pcoc f N ≫ DerivedCategory.Q.map
        (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  rw [← derivedPullbackComplexComparison_app_eq_pcoc,
    ← derivedPullbackComplexComparison_app_eq_pcoc]
  exact (derivedPullbackComplexComparison f.toLRSHom.toShHom).naturality φ

/-- **The composition cocycle of the affine comparison square, on a K-flat complex.** -/
theorem cmp_comp_of_kFlat (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) :
    (dpb (Spec.map h)).map (cmp g (DerivedCategory.Q.obj P)) ≫
        cmp h ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj
          (DerivedCategory.Q.obj P)) ≫
        (tilde.functor T).mapDerivedCategory.map (extComp g h (DerivedCategory.Q.obj P)) =
      fcomp g h ((tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≫
        cmp (g ≫ h) (DerivedCategory.Q.obj P) := by
  have hc : IsIso (extComparison (g ≫ h) P) :=
    (totalDerivedExtensionScalars.{u, u, u} (g ≫ h).hom).comparison_isIso_of_kFlat P hP
  have hf : IsIso (tildeFactor T
      (((ModuleCat.extendScalars.{u, u, u} (g ≫ h).hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P)) := by
    rw [tildeFactor]; infer_instance
  rw [← cancel_mono ((tilde.functor T).mapDerivedCategory.map (extComparison (g ≫ h) P) ≫
    tildeFactor T (((ModuleCat.extendScalars.{u, u, u} (g ≫ h).hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P))]
  simp only [Category.assoc]
  rw [cmp_fac (g ≫ h) P, reassoc_of% fcomp_naturality, reassoc_of% fcomp_fac,
    ← Functor.map_comp, tpc_comp, Functor.map_comp, Functor.map_comp,
    ← Functor.map_comp_assoc, extComp_fac, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, tildeFactor_naturality, reassoc_of% cmp_naturality,
    reassoc_of% cmp_fac h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Category.assoc]
  rw [cmp_fac g P, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    reassoc_of% pcoc_naturality]

/-- Naturality of the composition isomorphism `extComp g h` in the derived-category object. -/
theorem extComp_naturality {X Y : DerivedCategory (ModuleCat.{u} R)} (γ : X ⟶ Y) :
    extComp g h X ≫ (totalDerivedExtensionScalars.{u, u, u} (g ≫ h).hom).functor.map γ =
      (totalDerivedExtensionScalars.{u, u, u} h.hom).functor.map
          ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.map γ) ≫ extComp g h Y :=
  ((PseudoCoherence.derivedExtensionScalarsComp.{u, u} g.hom h.hom).hom.naturality γ).symm

/-- **The composition cocycle of the affine comparison square of Stacks 08DW.** For ring maps
`g : R ⟶ S` and `h : S ⟶ T` and `M ∈ D(R)`, the comparison for `g` pulled back along `Spec h`,
followed by the comparison for `h` and the composition isomorphism of derived extension of
scalars, is the composition isomorphism of Stacks 0D5S followed by the comparison for
`g ≫ h`. -/
theorem cmp_comp (M : DerivedCategory (ModuleCat.{u} R)) :
    (dpb (Spec.map h)).map (cmp g M) ≫
        cmp h ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj M) ≫
        (tilde.functor T).mapDerivedCategory.map (extComp g h M) =
      fcomp g h ((tilde.functor R).mapDerivedCategory.obj M) ≫ cmp (g ≫ h) M := by
  obtain ⟨P, hP, ⟨e⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative M
  have key := cmp_comp_of_kFlat g h P hP
  rw [← cancel_epi ((dpb (Spec.map h)).map ((dpb (Spec.map g)).map
    ((tilde.functor R).mapDerivedCategory.map e.hom)))]
  have hL : (dpb (Spec.map h)).map ((dpb (Spec.map g)).map
        ((tilde.functor R).mapDerivedCategory.map e.hom)) ≫
      (dpb (Spec.map h)).map (cmp g M) ≫
        cmp h ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj M) ≫
        (tilde.functor T).mapDerivedCategory.map (extComp g h M) =
      ((dpb (Spec.map h)).map (cmp g (DerivedCategory.Q.obj P)) ≫
        cmp h ((totalDerivedExtensionScalars.{u, u, u} g.hom).functor.obj
          (DerivedCategory.Q.obj P)) ≫
        (tilde.functor T).mapDerivedCategory.map (extComp g h (DerivedCategory.Q.obj P))) ≫
        (tilde.functor T).mapDerivedCategory.map
          ((totalDerivedExtensionScalars.{u, u, u} (g ≫ h).hom).functor.map e.hom) := by
    simp only [Category.assoc]
    rw [← Functor.map_comp, extComp_naturality, Functor.map_comp, reassoc_of% cmp_naturality,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, cmp_naturality]
  have hR : (dpb (Spec.map h)).map ((dpb (Spec.map g)).map
        ((tilde.functor R).mapDerivedCategory.map e.hom)) ≫
      fcomp g h ((tilde.functor R).mapDerivedCategory.obj M) ≫ cmp (g ≫ h) M =
      (fcomp g h ((tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≫
        cmp (g ≫ h) (DerivedCategory.Q.obj P)) ≫
        (tilde.functor T).mapDerivedCategory.map
          ((totalDerivedExtensionScalars.{u, u, u} (g ≫ h).hom).functor.map e.hom) := by
    simp only [Category.assoc]
    rw [cmp_naturality, ← reassoc_of% fcomp_naturality]
  rw [hL, hR, key]

end Cocycle

end AlgebraicGeometry.StandardModel

end
