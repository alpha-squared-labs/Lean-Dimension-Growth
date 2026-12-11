/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightParameterCurveQuotient
public import StacksFrontier.AlgebraicGeometry.Curves.ModelNormalization
public import StacksFrontier.AlgebraicGeometry.PicardScheme.Jacobian.PicardOfCurve
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingDivisorRationalPoints
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen

/-! Normalize the integral affine curve through two marked parameter
points and lift the points along the finite normalization morphism. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]

private theorem liftFinitePoint {Y X : Scheme.{0}} (ν : Y ⟶ X) [IsFinite ν] [Surjective ν]
    (s : Spec (.of K) ⟶ X) : ∃ t : Spec (.of K) ⟶ Y, t ≫ ν=s := by
  let f := pullback.snd ν s
  have : LocallyOfFiniteType f := MorphismProperty.pullback_snd ν s
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType ν).mp ‹IsFinite ν›).2
  have : Nonempty (pullback ν s : Scheme.{0}) := (Surjective.surj (f:=f)).nonempty
  have : JacobsonSpace (pullback ν s : Scheme.{0}) := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨y,hy⟩ : (closedPoints (pullback ν s : Scheme.{0})).Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦
    Set.empty_ne_univ (by rw [←closure_empty (X:=(pullback ν s : Scheme.{0})),←h,closure_closedPoints])
  let p := pointOfClosedPoint f y hy
  have sec : p ≫ pullback.snd ν s = 𝟙 _ := pointOfClosedPoint_comp f y hy
  refine ⟨p ≫ pullback.fst ν s,?_⟩
  rw [Category.assoc,pullback.condition,←Category.assoc,sec,Category.id_comp]

/-- The normalization is a smooth geometrically integral affine curve,
and both prescribed rational points lift to the normalization. -/
theorem parameterCurve_normalization (A : Type) [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (dim : ringKrullDim A=1) (a b : A →ₐ[K] K) :
    ∃ (C : Scheme.{0}) (ν : C ⟶ Spec (.of A)), IsFinite ν ∧ IsAffine C ∧
      SmoothOfRelativeDimension 1 (ν ≫ Spec.algebraMap K A) ∧ GeometricallyIntegral (ν ≫ Spec.algebraMap K A) ∧
      ∃ x y : Spec (.of K) ⟶ C, x ≫ ν=Spec.map (CommRingCat.ofHom a.toRingHom) ∧
        y ≫ ν=Spec.map (CommRingCat.ofHom b.toRingHom) := by
  classical
  let f := Spec.algebraMap K A
  have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsVariety K f := {}
  let C := normalizationSchemeOverField K f
  let ν := normalizationOverField K f
  have : IsFinite ν := isFinite_normalizationOverField K f
  have : Surjective ν := Scheme.surjective_normalization _ (finite_irreducibleComponents_of_locallyOfFiniteType K f)
  have : IsVariety K (ν ≫ f) := isVariety_normalizationOverField K f
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ f)
  have : IsNormal C := Scheme.isNormal_normalizationScheme _ (finite_irreducibleComponents_of_locallyOfFiniteType K f)
  have dimC : topologicalKrullDim C=1 := (topologicalKrullDim_normalizationSchemeOverField K f).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).trans dim)
  have : IsCurve K (ν ≫ f) := { topologicalKrullDim_eq_one := dimC }
  have : Smooth (ν ≫ f) := smooth_of_isRegular_over_perfectField _ (isRegular_of_isNormal_of_topologicalKrullDim_le_one C dimC.le)
  have : GeometricallyIrreducible (ν ≫ f) := Stacks.RigidifiedPicard.geometricallyIrreducible_of_isCurve_of_isSepClosed K _
  obtain ⟨x,hx⟩ := liftFinitePoint ν (Spec.map (CommRingCat.ofHom a.toRingHom))
  obtain ⟨y,hy⟩ := liftFinitePoint ν (Spec.map (CommRingCat.ofHom b.toRingHom))
  exact ⟨C,ν,inferInstance,isAffine_of_isAffineHom ν,Stacks.RigidifiedPicard.smoothOfRelativeDimension_one_of_isCurve K _,
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _,
    x,y,hx,hy⟩

/-- Any two distinct geometric points on a smooth connected affine
parameter variety admit a common smooth affine geometrically integral
curve mapping finitely to the parameter variety. Equal points require
the length-zero chain. -/
theorem exists_parameterCurveThroughPair (R : Type) [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    [Smooth (Spec.algebraMap K R)] [ConnectedSpace (Spec (.of R))] (x y : R →ₐ[K] K) :
    x=y ∨ ∃ (C : Scheme.{0}) (g : C ⟶ Spec (.of R)), IsFinite g ∧ IsAffine C ∧
      SmoothOfRelativeDimension 1 (g ≫ Spec.algebraMap K R) ∧ GeometricallyIntegral (g ≫ Spec.algebraMap K R) ∧
      ∃ a b : Spec (.of K) ⟶ C, a ≫ g=Spec.map (CommRingCat.ofHom x.toRingHom) ∧
        b ≫ g=Spec.map (CommRingCat.ofHom y.toRingHom) := by
  classical
  by_cases eq : x=y
  · exact Or.inl eq
  have : IsDomain R := (affine_isIntegral_iff (.of R)).mp (Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (Spec.algebraMap K R))
  obtain ⟨A,_,_,_,_,π,onto,dim,a,b,ha,hb⟩ := exists_parameterCurveQuotient R x y eq
  obtain ⟨C,ν,fin,aff,sm,gi,a',b',ea,eb⟩ := parameterCurve_normalization A dim a b
  let i := Spec.map (CommRingCat.ofHom π.toRingHom)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom π.toRingHom) onto
  have base : i ≫ Spec.algebraMap K R=Spec.algebraMap K A := by
    rw [←Spec.map_comp,←CommRingCat.ofHom_comp]
    exact congrArg (fun d : K →+* A ↦ Spec.map (CommRingCat.ofHom d)) (RingHom.ext π.commutes)
  refine Or.inr ⟨C,ν ≫ i,inferInstance,aff,?_,?_,a',b',?_,?_⟩
  · rwa [Category.assoc,base]
  · rwa [Category.assoc,base]
  · rw [←Category.assoc,ea,←Spec.map_comp]
    exact congrArg (fun t : R →ₐ[K] K ↦ Spec.map (CommRingCat.ofHom t.toRingHom)) ha
  · rw [←Category.assoc,eb,←Spec.map_comp]
    exact congrArg (fun t : R →ₐ[K] K ↦ Spec.map (CommRingCat.ofHom t.toRingHom)) hb

end DimensionGrowth
