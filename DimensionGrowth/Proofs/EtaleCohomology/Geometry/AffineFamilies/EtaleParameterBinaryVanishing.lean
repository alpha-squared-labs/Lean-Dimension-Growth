/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterAffineVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisChartContinuity
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleIndEtaleCohomology
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing

/-! SGA 7 I, Exposé I, 4.2(ii)(b,c) on the affine charts obtained by
projection to the parameters, with coefficients of binary-power exponent. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite IsLocalRing
open DimensionGrowth.EtaleCompactSections
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
local notation "C" => Ξ ⊗[L₀] (L₀ ⊗[P] A)

local notation "Y" => Spec (CommRingCat.of C)
local notation "π" => Spec.map (CommRingCat.ofHom (algebraMap Ξ C))

local instance : LocallyOfFiniteType (π) := by
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType K P A
  have finite : (algebraMap Ξ C).FiniteType :=
    RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ξ C)
  exact (HasRingHomProperty.Spec_iff («P» := @LocallyOfFiniteType)).mpr finite

private theorem parameterModel_binaryPower_zero {R : Type} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField D) p] (odd : p ≠ 2) (unit : IsUnit (p : R))
    {S : Scheme.{0}} [IsAffine S] (f : S ⟶ Spec (.of Ξ)) [LocallyOfFiniteType f]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (d q : ℕ) (dim : topologicalKrullDim (EtaleField.geometricFibreCone Ξ f).pt ≤ d) (high : d < q) :
    IsZero ((((sheafSections S.smallEtaleTopology (ModuleCat.{0} R)).obj (op (baseObject S))).rightDerived q).obj F) := by
  let Ω := SeparableClosure Ξ
  let g := Spec.map (CommRingCat.ofHom (algebraMap Ξ Ω))
  have twoD : (2 : D) ≠ 0 := fun h ↦ Ring.two_ne_zero
    (by rwa [ringChar.eq (ResidueField D) p]) (by simpa only [map_ofNat, map_zero] using congrArg (residue D) h)
  have twoK : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap D K) (IsFractionRing.injective D K)).mpr twoD
  let incl : AlgebraicClosure K →ₐ[K] Ξ := Algebra.TensorProduct.includeLeft
  let toΩ := (algebraMap Ξ Ω).comp (incl.toRingHom.comp (algebraMap K (AlgebraicClosure K)))
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero toΩ).mpr twoK⟩
  have : IsAffine (EtaleField.geometricFibreCone Ξ f).pt := inferInstanceAs (IsAffine (pullback g f))
  have : LocallyOfFiniteType (pullback.fst g f) := MorphismProperty.pullback_fst g f ‹LocallyOfFiniteType f›
  apply parameterConstantField_vanishing_of_geometricCohomology D k p unit f F q
  let pull := arithmeticPullback (EtaleField.etaleGaloisCone Ξ f).pt.hom (ModuleCat.{0} R)
  have bound := fourierGeometricAffineVanishing d Ω (pullback.fst g f)
    dim a
  have van := fourierModuleCohomology_zero_of_annihilator (pull.obj F) bound
    (coefficientAnnihilator_map pull ann) high
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (EndpointOrthogonality.geometricModuleDerivedSections (pull.obj F) q).addCommGroupIsoToAddEquiv.injective.subsingleton

/-- For an affine algebra of dimension at most k+d, projection to k
parameters and extension of the constants gives vanishing above d.
The coefficients may be any module sheaf killed by a fixed power of two. -/
theorem parameterProjection_binaryPower_zero {R : Type} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField D) p] (odd : p ≠ 2) (unit : IsUnit (p : R))
    (F : Sheaf (Spec (.of C)).smallEtaleTopology (ModuleCat.{0} R))
    (a : ℕ) (ann : 2^a • 𝟙 F = 0) (d q : ℕ)
    (dim : ringKrullDim A ≤ ((k + d : ℕ) : WithBot ℕ∞)) (high : d < q) :
    IsZero ((((sheafSections (Spec (.of C)).smallEtaleTopology (ModuleCat.{0} R)).obj
      (op (baseObject _))).rightDerived q).obj F) := by
  let f := (π)
  exact parameterModel_binaryPower_zero D k odd unit f F a ann d q
    (parameterProjection_geometricDimension D k A d dim) high

/-- The bound on a projected model persists on every affine étale
neighbourhood with any binary-power torsion coefficients on that neighbourhood. -/
theorem parameterProjection_binaryEtale_zero {R : Type} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField D) p] (odd : p ≠ 2) (unit : IsUnit (p : R))
    (W : (Y).Etale) [IsAffine W.left] (G : Sheaf W.left.smallEtaleTopology (ModuleCat.{0} R))
    (a : ℕ) (ann : 2^a • 𝟙 G = 0) (d q : ℕ)
    (dim : ringKrullDim A ≤ ((k+d : ℕ) : WithBot ℕ∞)) (high : d < q) :
    IsZero ((((sheafSections W.left.smallEtaleTopology (ModuleCat.{0} R)).obj
      (op (baseObject _))).rightDerived q).obj G) := by
  let f := (π)
  have : IsAffine ((𝟭 Scheme).obj W.left) := ‹IsAffine W.left›
  let W' := EtaleField.geometricModelChart Ξ f W
  have : LocallyQuasiFinite W'.hom := EtaleField.etaleQuasiFinite W'.hom
  have dimW : topologicalKrullDim W'.left ≤ d :=
    (quasiFinite_dimension_le W'.hom).trans (parameterProjection_geometricDimension D k A d dim)
  exact parameterModel_binaryPower_zero D k odd unit (W.hom ≫ f) G a ann d q dimW high

/-- The same dimension drop holds on any ind-étale extension of the
projected model, for the inverse image of the original coefficient sheaf. -/
theorem parameterProjection_indEtale_zero {R : Type} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField D) p] (odd : p ≠ 2) (unit : IsUnit (p : R))
    {T : Type} [CommRing T] [Algebra (C) T] (indEt : StacksDraft.IndEtale (C) T)
    (F : Sheaf (Y).smallEtaleTopology (ModuleCat.{0} R)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (d q : ℕ) (dim : ringKrullDim A ≤ ((k+d : ℕ) : WithBot ℕ∞)) (high : d < q) :
    IsZero ((((sheafSections (Spec (.of T)).smallEtaleTopology (ModuleCat.{0} R)).obj
      (op (baseObject _))).rightDerived q).obj
      ((arithmeticPullback (Spec.algebraMap (C) T) (ModuleCat.{0} R)).obj F)) := by
  apply EtaleField.indEtaleCohomology_zero indEt F q
  intro W aff
  have : IsAffine W.left := aff
  let pull := arithmeticPullback W.hom (ModuleCat.{0} R)
  exact parameterProjection_binaryEtale_zero D k A odd unit W (pull.obj F) a
    (coefficientAnnihilator_map pull ann) d q dim high

/-- On a projected chart, nearby cycles along an affine generic-member map
vanish above d. This uses all affine étale neighbourhoods of the point. -/
theorem parameterProjection_binaryNearby_zero {R : Type} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP (ResidueField D) p] (odd : p ≠ 2) (unit : IsUnit (p : R))
    {X Z : Scheme.{0}} (j : (Y) ⟶ X) [IsAffineHom j] (i : Z ⟶ X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (d q : ℕ) (dim : ringKrullDim A ≤ ((k+d : ℕ) : WithBot ℕ∞)) (high : d < q) :
    IsZero ((nearby j i F).homology q) := by
  apply nearby_zero_of_affine_bound j i F q
  intro W aff _
  have : IsAffine W.left := aff
  have : IsAffine ((𝟭 Scheme).obj W.left) := aff
  let H := (arithmeticPullback j (ModuleCat.{0} R)).obj F
  let G := (arithmeticPullback W.hom (ModuleCat.{0} R)).obj H
  have annG := coefficientAnnihilator_map (arithmeticPullback W.hom (ModuleCat.{0} R))
    (coefficientAnnihilator_map (arithmeticPullback j (ModuleCat.{0} R)) ann)
  exact (parameterProjection_binaryEtale_zero D k A odd unit W G a annG d q dim high).of_iso
    (EtaleSlice.etaleObjectCohomology W H q)

end DimensionGrowth.EtaleNearbyCycles
