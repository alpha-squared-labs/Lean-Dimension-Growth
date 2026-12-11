/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyParameterTrait
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierGeometricDVR
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineGeometricResidue
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricGermSeparable

/-! The geometric structure-ring stalk at the generic point of the special
parameter space in SGA 7 I, Exp. I, 4.2(ii). -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open DimensionGrowth.EtaleCompactSections
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (k : ℕ)
local notation "P" => MvPolynomial (Fin k) R
local notation "X" => Spec (.of P)

/-- Underlying point at the generic point of the special parameter space. -/
abbrev parameterSpecialPoint : X := ⟨specialGenericPrime R k, inferInstance⟩

abbrev parameterGeometricPoint := affineResidueGeometricPoint (specialGenericPrime R k)

abbrev geometricParameterRing := etaleCartierRingGerm (parameterGeometricPoint R k)

instance geometricParameter_henselian : HenselianLocalRing (geometricParameterRing R k) :=
  geometricGerm_henselian _

/-- The residue of the geometric local ring is the specified separable
closure of the ordinary parameter residue field. -/
def geometricParameterResidueEquiv : ResidueField (geometricParameterRing R k) ≃+*
    SeparableClosure (ResidueField (parameterLocalRing R k)) :=
  affineGeometricResidueEquiv (specialGenericPrime R k)

/-- Restriction of polynomial functions to the geometric local ring. -/
def parameterPolynomialGerm : P →+* geometricParameterRing R k :=
  affineCoordinateGerm (specialGenericPrime R k)

theorem parameterPolynomialGerm_injective : Function.Injective (parameterPolynomialGerm R k) :=
  (baseEtaleRingHom_injective _).comp (Scheme.ΓSpecIso (.of P)).symm.commRingCatIsoToRingEquiv.injective

/-- Every original uniformizer is still irreducible in the actual étale
stalk, and hence gives ramification index one before extending the constants. -/
theorem geometricParameter_uniformizer {π : R} (hπ : Irreducible π) :
    ∃ (_ : IsDomain (geometricParameterRing R k)) (_ : IsDiscreteValuationRing (geometricParameterRing R k)),
      Irreducible (parameterPolynomialGerm R k (MvPolynomial.C π)) := by
  let x := parameterSpecialPoint R k
  let s := parameterGeometricPoint R k
  let e := (Spec.stalkIso (.of P) x).symm.commRingCatIsoToRingEquiv
  have dv : IsDiscreteValuationRing ((X).presheaf.stalk x) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have sx : s default = x := affineResidueGeometricPoint_image (specialGenericPrime R k)
  have dv' : IsDiscreteValuationRing ((X).presheaf.stalk (s default)) := by
    rw [sx]
    exact dv
  let c := MvPolynomial.C (σ := Fin k) π
  let a := (Scheme.ΓSpecIso (.of P)).inv c
  apply etaleCartier_affineUniformizerData s a
  rw [sx]
  have h : Irreducible (algebraMap P (parameterLocalRing R k) c) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (parameter_maximalIdeal R k hπ)
  have eq := ConcreteCategory.congr_hom (Spec.algebraMap_stalkIso_inv (R := .of P) (x := x)) c
  change e (algebraMap P (parameterLocalRing R k) c) = (X).presheaf.germ ⊤ x trivial a at eq
  rw [← eq]
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr h

instance geometricParameter_isDomain : IsDomain (geometricParameterRing R k) :=
  let h := IsDiscreteValuationRing.exists_irreducible R
  (geometricParameter_uniformizer R k h.choose_spec).choose

instance geometricParameter_isDVR : IsDiscreteValuationRing (geometricParameterRing R k) :=
  let h := IsDiscreteValuationRing.exists_irreducible R
  (geometricParameter_uniformizer R k h.choose_spec).choose_spec.choose

local notation "G" => geometricParameterRing R k
local notation "E" => FractionRing G
local notation "L" => FractionRing (MvPolynomial (Fin k) (FractionRing R))

/-- The rational parameter functions act in the generic field of the
geometric trait. -/
def parameterGenericEmbedding : L →+* E :=
  let g := (algebraMap G E).comp (parameterPolynomialGerm R k)
  let inj := (IsFractionRing.injective G E).comp (parameterPolynomialGerm_injective R k)
  (IsFractionRing.lift (K := FractionRing P) (g := g) inj).comp
    (((FractionRing.algEquiv (parameterLocalRing R k) (FractionRing P)).toRingEquiv.toRingHom).comp
      (parameterFractionEquiv R k).symm.toRingHom)

instance parameterGenericAlgebra : Algebra L E := (parameterGenericEmbedding R k).toAlgebra

theorem parameterGenericEmbedding_polynomial (a : P) :
    parameterGenericEmbedding R k (algebraMap _ L (MvPolynomial.map (algebraMap R (FractionRing R)) a)) =
      algebraMap G E (parameterPolynomialGerm R k a) := by
  rw [← parameterFractionEquiv_polynomial R k a]
  let A := parameterLocalRing R k
  let h := (IsFractionRing.injective G E).comp (parameterPolynomialGerm_injective R k)
  change IsFractionRing.lift (K := FractionRing P) (g := (algebraMap G E).comp (parameterPolynomialGerm R k)) h
    ((FractionRing.algEquiv A (FractionRing P)) ((parameterFractionEquiv R k).symm
      ((parameterFractionEquiv R k) (algebraMap A (FractionRing A) (algebraMap P A a))))) = _
  rw [RingEquiv.symm_apply_apply,AlgEquiv.commutes,← IsScalarTower.algebraMap_apply,IsFractionRing.lift_algebraMap]
  rfl

/-- The generic field of the actual strict local trait is separable
algebraic over the rational parameter field. -/
instance geometricParameter_generic_separable : Algebra.IsSeparable L E := by
  let s := parameterGeometricPoint R k
  let B : Type := Γ(X,⊤)
  let f : B →+* L := ((algebraMap _ L).comp (MvPolynomial.map (σ := Fin k)
    (algebraMap R (FractionRing R)))).comp (Scheme.ΓSpecIso (.of P)).hom.hom
  let : Algebra B L := f.toAlgebra
  let : Algebra B E := ((parameterGenericEmbedding R k).comp f).toAlgebra
  have : IsScalarTower B L E := IsScalarTower.of_algebraMap_eq' rfl
  apply geometricGerm_separable_fraction (F := L) («X» := X) s
  apply RingHom.ext
  intro a
  let b := (Scheme.ΓSpecIso (.of P)).hom a
  have eq : (Scheme.ΓSpecIso (.of P)).inv b = a := Iso.hom_inv_id_apply _ a
  have atPoint : parameterPolynomialGerm R k b = baseEtaleRingHom s a :=
    congrArg (baseEtaleRingHom s) eq
  have value := (parameterGenericEmbedding_polynomial R k b).symm
  rw [atPoint] at value
  exact value

/-- The dimension bound of 4.2(ii)(b) over the generic field of the
specified geometric local ring, for every finite-type affine chart. -/
theorem geometricParameter_projection_bound (d : ℕ) (A : Type) [CommRing A]
    [Algebra (FractionRing R) A] [Algebra.FiniteType (FractionRing R) A]
    [Algebra (MvPolynomial (Fin k) (FractionRing R)) A]
    [IsScalarTower (FractionRing R) (MvPolynomial (Fin k) (FractionRing R)) A]
    (bound : ringKrullDim A ≤ ((k+d : ℕ) : WithBot ℕ∞)) :
    ringKrullDim ((L ⊗[MvPolynomial (Fin k) (FractionRing R)] A) ⊗[L] E) ≤ d :=
  geometricProjection_bound (FractionRing R) k d A bound E

end DimensionGrowth.EtaleNearbyCycles
