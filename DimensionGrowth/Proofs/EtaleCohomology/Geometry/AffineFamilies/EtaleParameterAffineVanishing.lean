/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCohomologyBound
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterGeometricCohomology

/-! The projected affine charts of SGA 7 I, Exposé I, 4.2(ii)(b,c).
Their geometric dimension controls cohomology over the pro-p parameter
field through the affine vanishing estimate on standard affine spaces. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "Ab" => AddCommGrpCat.{1}
local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology Ab :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology Ab) := by
  let := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab
  let := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} S.smallEtaleTopology Ab
  exact hasExt_of_enoughInjectives.{1} _
open IsLocalRing
open scoped TensorProduct
variable (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [HenselianLocalRing D] [IsSepClosed (ResidueField D)] (k : ℕ)
local notation "K" => FractionRing D
local notation "P" => MvPolynomial (Fin k) K
local notation "L₀" => FractionRing P
local notation "E" => FractionRing (geometricParameterRing D k)
local notation "Ξ" => parameterConstantExtension D k
local instance : Field Ξ := (parameterConstantExtension_isField D k).toField
local instance : Algebra E Ξ := Algebra.TensorProduct.rightAlgebra
local instance : Algebra L₀ Ξ := ((algebraMap E Ξ).comp (algebraMap L₀ E)).toAlgebra
variable (A : Type) [CommRing A] [Algebra (FractionRing D) A] [Algebra.FiniteType (FractionRing D) A]
  [Algebra (MvPolynomial (Fin k) (FractionRing D)) A]
  [IsScalarTower (FractionRing D) (MvPolynomial (Fin k) (FractionRing D)) A]
local notation "B" => L₀ ⊗[P] A
local notation "C" => Ξ ⊗[L₀] B
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap Ξ C))
local notation "Ω" => SeparableClosure Ξ

/-- Base change along an algebraic extension and its separable closure preserves
the dimension bound of the original affine algebra. -/
private theorem algebraicParameter_dimension (K₁ : Type) [Field K₁] (A₁ : Type) [CommRing A₁]
    [Algebra K₁ A₁] (T : Type) [Field T] [Algebra K₁ T] [Algebra.IsAlgebraic K₁ T]
    (d : ℕ) (bound : ringKrullDim A₁ ≤ d) :
    topologicalKrullDim (EtaleField.geometricFibreCone T
      (Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[K₁] A₁))))).pt ≤ d := by
  let U := SeparableClosure T
  have : Algebra.IsAlgebraic K₁ U := Algebra.IsAlgebraic.trans K₁ T U
  let Z := T ⊗[K₁] A₁
  let iso := pullbackSpecIso T U Z
  rw [EtaleField.geometricFibreCone_pt, (Scheme.homeoOfIso iso).isHomeomorph.topologicalKrullDim_eq,
    show topologicalKrullDim (Spec (.of (U ⊗[T] Z))) = ringKrullDim (U ⊗[T] Z) from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _]
  let e := (Algebra.TensorProduct.cancelBaseChange K₁ T T U A₁).toRingEquiv.trans
    (Algebra.TensorProduct.comm K₁ U A₁).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e]
  have : FaithfulSMul A₁ (A₁ ⊗[K₁] U) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Algebra.TensorProduct.includeLeft_injective (S := K₁) (A := A₁) (algebraMap K₁ U).injective)
  have : Algebra.IsIntegral K₁ U := Algebra.IsAlgebraic.isIntegral
  rw [dimension_eq_of_integral_extension (R := A₁) (A := A₁ ⊗[K₁] U)]
  exact bound

/-- The scheme-theoretic geometric fibre used by the descent functor has the
expected dimension after projecting to k parameters. -/
theorem parameterProjection_geometricDimension (d : ℕ) (dim : ringKrullDim A ≤ ((k + d : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (EtaleField.geometricFibreCone Ξ f).pt ≤ d := by
  let : Algebra.IsIntegral E Ξ :=
    (Algebra.TensorProduct.commRight K E (AlgebraicClosure K)).isIntegral_iff.mp inferInstance
  have : IsScalarTower L₀ E Ξ := IsScalarTower.of_algebraMap_eq' (R := L₀) (S := E) (A := Ξ) rfl
  have : Algebra.IsAlgebraic L₀ Ξ := Algebra.IsAlgebraic.trans L₀ E Ξ
  exact algebraicParameter_dimension L₀ B Ξ d (genericProjection_bound K k d A dim)

/-- An affine chart of dimension at most k+d, after projection to k parameters,
has vanishing cohomology in degrees above d over the parameter field.
The affine-space bounds enter only over its separable closure. -/
theorem parameterProjection_zero_of_affineSpace_bound {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p]
    (unit : IsUnit (p : R)) (F : Sheaf (Spec (.of C)).smallEtaleTopology M)
    (N : ℕ) (pos : 0 < N) (ann : (N : R) = 0) (d q : ℕ)
    (dim : ringKrullDim A ≤ ((k + d : ℕ) : WithBot ℕ∞)) (high : d < q)
    (spaces : ∀ e, 0 < e → e ≤ d → (Spec (.of (MvPolynomial (Fin e) Ω))).etaleCohomologicalDimension ≤ e) :
    IsZero ((((sheafSections (Spec (.of C)).smallEtaleTopology M).obj (op (baseObject _))).rightDerived q).obj F) := by
  apply parameterConstantField_vanishing_of_geometricCohomology D k p unit f F q
  let g := Spec.map (CommRingCat.ofHom (algebraMap Ξ Ω))
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType K P A
  have finite : (algebraMap Ξ C).FiniteType :=
    RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ξ C)
  have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff («P» := @LocallyOfFiniteType)).mpr finite
  have : IsAffine (EtaleField.geometricFibreCone Ξ f).pt := inferInstanceAs (IsAffine (pullback g f))
  have : LocallyOfFiniteType (pullback.fst g f) := MorphismProperty.pullback_fst g f ‹LocallyOfFiniteType f›
  exact affineSections_zero_of_affineSpace_bound (pullback.fst g f) _ N pos ann d q
    (parameterProjection_geometricDimension D k A d dim) high spaces
end DimensionGrowth.EtaleNearbyCycles
