/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGeometricCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitConstantField
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyAffineDimension
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact
import Mathlib.RingTheory.Jacobson.Artinian

/-! Descent over a field with pro-p absolute Galois group, applied to the
field of the geometric parameter trait in SGA 7 I, Exp. I, 4.2(ii). -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits ZeroObject AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleCech
namespace DimensionGrowth.EtaleField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R]
variable (K : Type) [Field K] {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of K))
local notation "M" => ModuleCat.{0} R
local notation "Y" => (geometricFibreCone K f).pt
local notation "s" => (etaleGaloisCone K f).pt.hom
local notation "sec" => (sheafSections (Y).smallEtaleTopology M).obj (op (baseObject (Y)))
local notation "π" => EtaleBaseChange.push f R

/-- For p invertible and pro-p absolute Galois group, the total-space
cohomology injects into geometric cohomology through the fixed submodule
of the higher-direct-image stalk. -/
@[no_expose] def proP_geometricCohomologyEmbedding (p : ℕ) [Fact p.Prime] (unit : IsUnit (p : R))
    (wild : ∀ U : OpenNormalSubgroup (Gal(SeparableClosure K/K)),
      IsPGroup p (Gal(SeparableClosure K/K) ⧸ U.toSubgroup))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (q : ℕ) :
    ((((sheafSections X.smallEtaleTopology M).obj (op (baseObject X))).rightDerived q).obj F) →ₗ[R]
      ((sec).rightDerived q).obj ((arithmeticPullback (s) M).obj F) :=
  ((geometricHigherSections K f q).app F).toLinearEquiv.toLinearMap.comp
    ((fieldStalkInvariants K (((π).rightDerived q).obj F)).subtype.comp
      (proP_cohomologyInvariants K p unit wild f F q).toLinearMap)

theorem proP_geometricCohomologyEmbedding_injective (p : ℕ) [Fact p.Prime] (unit : IsUnit (p : R))
    (wild : ∀ U : OpenNormalSubgroup (Gal(SeparableClosure K/K)),
      IsPGroup p (Gal(SeparableClosure K/K) ⧸ U.toSubgroup))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (q : ℕ) :
    Function.Injective (proP_geometricCohomologyEmbedding K f p unit wild F q) :=
  ((geometricHigherSections K f q).app F).toLinearEquiv.injective.comp
    (Subtype.val_injective.comp (proP_cohomologyInvariants K p unit wild f F q).injective)

/-- The image is the fixed submodule for the stalk action transported
through the geometric comparison. -/
theorem proP_geometricCohomologyEmbedding_range (p : ℕ) [Fact p.Prime] (unit : IsUnit (p : R))
    (wild : ∀ U : OpenNormalSubgroup (Gal(SeparableClosure K/K)),
      IsPGroup p (Gal(SeparableClosure K/K) ⧸ U.toSubgroup))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (q : ℕ) :
    LinearMap.range (proP_geometricCohomologyEmbedding K f p unit wild F q) =
      (fieldStalkInvariants K (((π).rightDerived q).obj F)).map
        ((geometricHigherSections K f q).app F).toLinearEquiv.toLinearMap := by
  let a := proP_cohomologyInvariants K p unit wild f F q
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨(a y).val,(a y).property,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨a.symm ⟨y,hy⟩,?_⟩
    change ((geometricHigherSections K f q).app F).toLinearEquiv (a (a.symm ⟨y,hy⟩)).val = _
    rw [a.apply_symm_apply]
    rfl

/-- With pro-p absolute Galois group and p invertible in the coefficients,
vanishing on the geometric fibre implies vanishing over the ground field. -/
theorem proP_vanishing_of_geometricCohomology (p : ℕ) [Fact p.Prime] (unit : IsUnit (p : R))
    (wild : ∀ U : OpenNormalSubgroup (Gal(SeparableClosure K/K)),
      IsPGroup p (Gal(SeparableClosure K/K) ⧸ U.toSubgroup))
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (q : ℕ)
    (zero : IsZero (((sec).rightDerived q).obj ((arithmeticPullback (s) M).obj F))) :
    IsZero ((((sheafSections X.smallEtaleTopology M).obj (op (baseObject X))).rightDerived q).obj F) := by
  have := ModuleCat.isZero_iff_subsingleton.mp zero
  exact ModuleCat.isZero_iff_subsingleton.mpr ((proP_geometricCohomologyEmbedding_injective K f p unit wild F q).subsingleton)

end DimensionGrowth.EtaleField

namespace DimensionGrowth.EtaleNearbyCycles
open IsLocalRing
set_option quotPrecheck false
variable (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [HenselianLocalRing A] [IsSepClosed (ResidueField A)] (k : ℕ)
local notation "Ξ" => parameterConstantExtension A k
local instance : Field Ξ := (parameterConstantExtension_isField A k).toField
/-- The descent implication in SGA 7 I, Exp. I, 4.2(ii)(c), on affine
charts over the field of (a), with geometric fibre over its separable closure. -/
theorem parameterConstantField_vanishing_of_geometricCohomology {Λ : Type} [CommRing Λ] (p : ℕ)
    [Fact p.Prime] [CharP (ResidueField A) p] (unit : IsUnit (p : Λ)) {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (CommRingCat.of Ξ)) (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) (q : ℕ)
    (zero : IsZero ((((sheafSections (EtaleField.geometricFibreCone Ξ f).pt.smallEtaleTopology (ModuleCat Λ)).obj
      (op (baseObject (EtaleField.geometricFibreCone Ξ f).pt))).rightDerived q).obj
      ((arithmeticPullback (EtaleField.etaleGaloisCone Ξ f).pt.hom (ModuleCat Λ)).obj F))) :
    IsZero ((((sheafSections X.smallEtaleTopology (ModuleCat Λ)).obj (op (baseObject X))).rightDerived q).obj F) :=
  EtaleField.proP_vanishing_of_geometricCohomology Ξ f p unit (parameterConstantField_proP A k p) F q zero
end DimensionGrowth.EtaleNearbyCycles

namespace DimensionGrowth.EtaleNearbyCycles
open IsLocalRing
open scoped TensorProduct
set_option quotPrecheck false

section
variable (K : Type) [Field K] (k : ℕ)
local notation "P" => MvPolynomial (Fin k) K
local notation "L" => FractionRing P

/-- When the projection has at least as many coordinates as the dimension of
the chart, its generic fibre is finite after arbitrary extension of scalars. -/
theorem genericProjection_finite_of_dimension_le (A : Type) [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [Algebra P A] [IsScalarTower K P A]
    (dim : ringKrullDim A ≤ k) (T : Type) [CommRing T] [Algebra L T] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[L] (L ⊗[P] A))))) := by
  let B := L ⊗[P] A
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType K P A
  have : Algebra.FiniteType L B := inferInstance
  have bound := genericProjection_bound K k 0 A (by simpa using dim)
  have : Module.Finite L B := (Module.finite_iff_krullDimLE_zero L B).mpr
    (Ring.krullDimLE_iff.mpr bound)
  apply (IsFinite.SpecMap_iff _).mpr
  change (algebraMap T (T ⊗[L] B)).Finite
  rw [RingHom.finite_algebraMap]
  infer_instance
end

variable (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [HenselianLocalRing D] [IsSepClosed (ResidueField D)] (k : ℕ)
local notation "K" => FractionRing D
local notation "P" => MvPolynomial (Fin k) K
local notation "L" => FractionRing P
local notation "E" => FractionRing (geometricParameterRing D k)
local notation "Ξ" => parameterConstantExtension D k
local instance : Field Ξ := (parameterConstantExtension_isField D k).toField
local instance : Algebra E Ξ := Algebra.TensorProduct.rightAlgebra
local instance : Algebra L Ξ := ((algebraMap E Ξ).comp (algebraMap L E)).toAlgebra
variable (A : Type) [CommRing A] [Algebra (FractionRing D) A] [Algebra.FiniteType (FractionRing D) A]
  [Algebra (MvPolynomial (Fin k) (FractionRing D)) A]
  [IsScalarTower (FractionRing D) (MvPolynomial (Fin k) (FractionRing D)) A]
local notation "B" => L ⊗[P] A
local notation "Y" => Spec (.of (Ξ ⊗[L] B))

/-- SGA 7 I, 4.2(ii)(b,c) on a projected affine chart of dimension at most
the number of projection coordinates. Over the pro-p parameter field all
positive degrees vanish for sheaves of modules with p invertible. -/
theorem parameterProjection_positive_zero_of_dimension_le (dim : ringKrullDim A ≤ k)
    {Λ : Type} [CommRing Λ] (p : ℕ) [Fact p.Prime] [CharP (ResidueField D) p]
    (unit : IsUnit (p : Λ)) (F : Sheaf (Y).smallEtaleTopology (ModuleCat.{0} Λ)) (q : ℕ) :
    IsZero ((((sheafSections (Y).smallEtaleTopology (ModuleCat Λ)).obj
      (op (baseObject Y))).rightDerived (q+1)).obj F) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap Ξ (Ξ ⊗[L] B)))
  have : IsFinite f := genericProjection_finite_of_dimension_le K k A dim Ξ
  apply parameterConstantField_vanishing_of_stalk D k p unit f F (q+1)
  exact (EtaleLinearHom.geometricStalks (Spec (.of Ξ)) Λ default).map_isZero
    (EtaleBaseChange.finite_higherDirectImage_zero f Λ F q)
end DimensionGrowth.EtaleNearbyCycles

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleField
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X U Z : Scheme.{0}} (j : U ⟶ X) [hj : IsAffineHom j] (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) {κ : Type} [Field κ] [IsSepClosed κ]
  (z : Spec (CommRingCat.of κ) ⟶ Z) (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
  (unit : IsUnit (p : R)) (wild : ∀ N : OpenNormalSubgroup (Gal(SeparableClosure K/K)),
    IsPGroup p (Gal(SeparableClosure K/K) ⧸ N.toSubgroup))
local notation "M" => ModuleCat.{0} R
local notation "Nb" => (affinePointedEtale (z ≫ i)).FullSubcategory
local notation:max "B" V:arg => (etaleBaseChange j).obj (V).obj.obj

include hj unit wild in
/-- A geometric vanishing on the individual affine generic neighbourhoods,
after extending the given parameter field to its separable closure, implies
vanishing of the actual nearby-cycle stalk in the same degree. -/
theorem nearbyStalk_zero_of_proP_geometricCharts (q : ℕ)
    (ground : ∀ V : Nb, (B V).left ⟶ Spec (CommRingCat.of K))
    (vanish : ∀ V : Nb,
      let W := B V
      let c := geometricFibreCone K (ground V)
      let s := (etaleGaloisCone K (ground V)).pt.hom
      let A := (arithmeticPullback W.hom M).obj ((arithmeticPullback j M).obj F)
      IsZero ((((sheafSections c.pt.smallEtaleTopology M).obj (op (baseObject c.pt))).rightDerived q).obj
        ((arithmeticPullback s M).obj A))) :
    IsZero ((Scheme.pointSmallEtale z).sheafFiber.obj ((nearby j i F).homology q)) := by
  apply nearbyStalk_zero_of_affine j i F z q
  intro V
  let W := (etaleBaseChange j).obj V.obj.obj
  have : IsAffine V.obj.obj.left := V.property
  have : IsAffine W.left := (affine_generic_neighbourhood j V.obj.obj).1
  let A := (arithmeticPullback j M).obj F
  let e := EtaleSlice.etaleObjectCohomology W A q
  exact (proP_vanishing_of_geometricCohomology K (ground V) p unit wild
    ((arithmeticPullback W.hom M).obj A) q (vanish V)).of_iso e
end DimensionGrowth.EtaleNearbyCycles
