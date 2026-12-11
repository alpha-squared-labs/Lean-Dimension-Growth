/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineGermFibreSquare
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterPointComparison
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleProjectionTensorBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleTraitConstantField

/-! SGA 7 I, Exposé I, 4.2(ii)(b,c). The projected model in the dimension
estimate and the base changed strict-local chart over the original trait. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [HenselianLocalRing D] [IsSepClosed (ResidueField D)] (k : ℕ)
local notation "K" => FractionRing D
local notation "Ω" => AlgebraicClosure (FractionRing D)
local notation "P" => MvPolynomial (Fin k) D
local notation "Q" => MvPolynomial (Fin k) (FractionRing D)
local notation "L" => FractionRing (MvPolynomial (Fin k) (FractionRing D))
local notation "E" => FractionRing (geometricParameterRing D k)
local notation "Ξ" => parameterConstantExtension D k
local instance strictModelParameterField : Field Ξ := (parameterConstantExtension_isField D k).toField
local instance strictModelPolynomialAlgebra : Algebra (P) (Q) := (MvPolynomial.map (algebraMap D (K))).toAlgebra
local instance strictModelParameterFractionAlgebra : Algebra (E) Ξ := Algebra.TensorProduct.rightAlgebra
local instance strictModelGenericFractionAlgebra : Algebra (L) Ξ := ((algebraMap (E) Ξ).comp (algebraMap (L) (E))).toAlgebra
local instance strictModelGenericPolynomialAlgebra : Algebra (Q) Ξ := ((algebraMap (L) Ξ).comp (algebraMap (Q) (L))).toAlgebra
local instance strictModelOriginalPolynomialAlgebra : Algebra (P) Ξ := ((algebraMap (Q) Ξ).comp (algebraMap (P) (Q))).toAlgebra
local instance strictModelGenericFractionTower : IsScalarTower (Q) (L) Ξ := IsScalarTower.of_algebraMap_eq' (R := (Q)) (S := (L)) (A := Ξ) rfl
local instance strictModelPolynomialTower : IsScalarTower (P) (Q) Ξ := IsScalarTower.of_algebraMap_eq' (R := (P)) (S := (Q)) (A := Ξ) rfl
local instance strictModelGeometricAlgebra : Algebra D Ω := ((algebraMap (K) Ω).comp (algebraMap D (K))).toAlgebra
variable (R : Type) [CommRing R] [Algebra (MvPolynomial (Fin k) D) R]
  [Algebra D R] [IsScalarTower D (MvPolynomial (Fin k) D) R]
variable (B : BigEtaleSite.{0}) (hR : B.Contains (Spec (.of R))) (x : GeometricPoint (Spec (.of R)))
  (hP : B.Contains (Spec (.of (MvPolynomial (Fin k) D))))
local notation "s" => x.map (Spec.algebraMap (P) R)
variable (centre : ((x.map (Spec.algebraMap (MvPolynomial (Fin k) D) R)).hom default).asIdeal = specialGenericPrime D k)
local notation "G" => ↥(etaleLocalRing B (Spec (.of (P))) hP (s))
local notation "A" => ↥(etaleLocalRing B (Spec (.of R)) hR x)
local notation "C" => R ⊗[P] (G)
local notation "M" => ↥(projectedGenericModelRing (P) (Q) (L) Ξ R)
local instance strictModelCoordinateRing : CommRing (M) := (projectedGenericModelRing (P) (Q) (L) Ξ R).commRing
local instance strictModelGermPolynomialAlgebra : Algebra (P) (G) := (affineStrictGerm B hP (s)).toAlgebra
local instance strictModelGermBaseAlgebra : Algebra D (G) := ((affineStrictGerm B hP (s)).comp MvPolynomial.C).toAlgebra
local instance strictModelGermBaseTower : IsScalarTower D (P) (G) := IsScalarTower.of_algebraMap_eq' («R» := D) (S := (P)) («A» := (G)) rfl

/-- The actual parameter base change of the original chart over the geometric
generic point is the model used by the finite-type dimension estimate. -/
def strictProjectionModelEquiv : Ω ⊗[D] (C) ≃+* (M) := by
  let e := strictParameterPointGenericFibreEquiv D k B hP (s) centre
  let coordinates (p : P) : e (1 ⊗ₜ[D] algebraMap (P) (G) p) = algebraMap (P) Ξ p :=
    strictParameterPointGenericFibreEquiv_polynomial D k B hP (s) centre p
  exact (projectionChartEquiv R e coordinates).trans (projectedGenericModelEquiv (P) (Q) (L) Ξ R).symm.toRingEquiv

omit [HenselianLocalRing D] [IsSepClosed (ResidueField D)] in
/-- The comparison preserves original chart coordinates and geometric
constants, including before passage to the strict source germ. -/
theorem strictProjectionModelEquiv_original (u : Ω) (r : R) :
    strictProjectionModelEquiv D k R B x hP centre (u ⊗ₜ[D] (r ⊗ₜ[P] 1)) =
      (algebraMap Ω Ξ u) ⊗ₜ[L] (1 ⊗ₜ[Q] (1 ⊗ₜ[P] r)) := by
  let e := strictParameterPointGenericFibreEquiv D k B hP (s) centre
  change (projectedGenericModelEquiv (P) (Q) (L) Ξ R).symm ((e (u ⊗ₜ[D] 1)) ⊗ₜ[P] r) = _
  rw [projectedGenericModelEquiv_symm_tmul]
  exact congrArg (fun z : Ξ ↦ z ⊗ₜ[L] (1 ⊗ₜ[Q] (1 ⊗ₜ[P] r))) (e.commutes u)

local instance strictModelSourceGermAlgebra : Algebra R (A) := (affineStrictGerm B hR x).toAlgebra
local instance strictModelSourceBaseAlgebra : Algebra D (A) := ((affineStrictGerm B hR x).comp (algebraMap D R)).toAlgebra
local instance strictModelSourceBaseTower : IsScalarTower D R (A) := IsScalarTower.of_algebraMap_eq' («R» := D) (S := R) («A» := (A)) rfl
local instance strictModelProjectionAlgebra : Algebra (C) (A) := (affineStrictProjectionTensor B hR x hP).toRingHom.toAlgebra
local instance strictModelProjectionTower : IsScalarTower R (C) (A) := IsScalarTower.of_algebraMap_eq fun r ↦ by
  change _ = affineStrictProjectionTensor B hR x hP (r ⊗ₜ[P] 1)
  simp [affineStrictProjectionTensor]
local instance strictModelProjectionBaseTower : IsScalarTower D (C) (A) := IsScalarTower.to₁₃₄ D R (C) (A)

/-- The map from the geometric generic fibre of the original affine chart
to the projected coordinate algebra (on rings). -/
def geometricChartToProjectedModel : Ω ⊗[D] R →+* (M) :=
  (strictProjectionModelEquiv D k R B x hP centre).toRingHom.comp
    (affineBaseChangeMap D Ω R (C)).toRingHom

/-- The projected coordinate algebra maps to the original strict geometric
fibre; this is the map along which its coefficient sheaf will be pulled back. -/
def projectedModelToStrictFibre : (M) →+* Ω ⊗[D] (A) :=
  (affineBaseChangeMap D Ω (C) (A)).toRingHom.comp
    (strictProjectionModelEquiv D k R B x hP centre).symm.toRingHom

omit [HenselianLocalRing D] [IsSepClosed (ResidueField D)] in
theorem projectedModelToStrictFibre_comp :
    (projectedModelToStrictFibre D k R B hR x hP centre).comp (geometricChartToProjectedModel D k R B x hP centre) =
      (affineBaseChangeMap D Ω R (A)).toRingHom := by
  unfold projectedModelToStrictFibre geometricChartToProjectedModel
  rw [RingHom.comp_assoc, ← RingHom.comp_assoc (affineBaseChangeMap D Ω R (C)).toRingHom _ _,
    RingEquiv.symm_toRingHom_comp_toRingHom, RingHom.id_comp]
  exact affineBaseChangeMap_comp D Ω R (C) (A)

omit [HenselianLocalRing D] [IsSepClosed (ResidueField D)] in
/-- The actual geometric generic fibre of the source strict germ is
ind-étale over the projected algebra used in the dimension bound. -/
theorem projectedModelToStrictFibre_indEtale :
    letI : Algebra (M) (Ω ⊗[D] (A)) := (projectedModelToStrictFibre D k R B hR x hP centre).toAlgebra
    StacksDraft.IndEtale (M) (Ω ⊗[D] (A)) := by
  let g := affineBaseChangeMap D Ω (C) (A)
  let : Algebra (Ω ⊗[D] (C)) (Ω ⊗[D] (A)) := g.toRingHom.toAlgebra
  let : Algebra (M) (Ω ⊗[D] (A)) := (projectedModelToStrictFibre D k R B hR x hP centre).toAlgebra
  have h := StacksDraft.indEtale_tensorProduct_right D (C) (A) Ω (fun _ _ ↦ rfl)
    (strictParameterProjection_indEtale B hR x hP)
  apply StacksDraft.indEtale_of_equiv (strictProjectionModelEquiv D k R B x hP centre) (RingEquiv.refl _) _ h
  intro c
  exact congrArg g (RingEquiv.symm_apply_apply _ c).symm

end DimensionGrowth.EtaleNearbyCycles
