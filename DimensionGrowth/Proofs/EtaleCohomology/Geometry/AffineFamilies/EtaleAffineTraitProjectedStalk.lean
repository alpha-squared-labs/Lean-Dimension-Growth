/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictProjectionModel
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterBinaryPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyMilnorCohomology

/-! SGA 7 I, Exposé I, 4.2(ii). Binary cohomology of the original strict
geometric fibre on an affine chart projected from a special-fibre point. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Opposite
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleBaseChange
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option quotPrecheck false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000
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
local instance projectedStalkParameterField : Field Ξ := (parameterConstantExtension_isField D k).toField
local instance projectedStalkPolynomialAlgebra : Algebra (P) (Q) := (MvPolynomial.map (algebraMap D (K))).toAlgebra
local instance projectedStalkParameterFractionAlgebra : Algebra (E) Ξ := Algebra.TensorProduct.rightAlgebra
local instance projectedStalkGenericFractionAlgebra : Algebra (L) Ξ := ((algebraMap (E) Ξ).comp (algebraMap (L) (E))).toAlgebra
local instance projectedStalkGeometricAlgebra : Algebra D Ω := ((algebraMap (K) Ω).comp (algebraMap D (K))).toAlgebra
variable (R : Type) [CommRing R] [Algebra (MvPolynomial (Fin k) D) R]
  [Algebra D R] [IsScalarTower D (MvPolynomial (Fin k) D) R]
  [Algebra.FiniteType (FractionRing D) ((FractionRing D) ⊗[D] R)]
variable (B : BigEtaleSite.{0}) (hR : B.Contains (Spec (.of R))) (x : GeometricPoint (Spec (.of R)))
  (hP : B.Contains (Spec (.of (MvPolynomial (Fin k) D))))
  (centre : ((x.map (Spec.algebraMap (MvPolynomial (Fin k) D) R)).hom default).asIdeal = specialGenericPrime D k)
local notation "G" => ↥(etaleLocalRing B (Spec (.of R)) hR x)
local instance projectedStalkGermAlgebra : Algebra R (G) := (affineStrictGerm B hR x).toAlgebra
local instance projectedStalkGermBaseAlgebra : Algebra D (G) := ((affineStrictGerm B hR x).comp (algebraMap D R)).toAlgebra
local instance projectedStalkGermBaseTower : IsScalarTower D R (G) := IsScalarTower.of_algebraMap_eq' («R» := D) (S := R) (A := (G)) rfl
local notation "Aη" => (Q) ⊗[P] R
local notation "M" => ↥(projectedGenericModelRing (P) (Q) (L) Ξ R)
local instance projectedStalkCoordinateRing : CommRing (M) := (projectedGenericModelRing (P) (Q) (L) Ξ R).commRing
local notation "T" => Ω ⊗[D] (G)
local notation "U" => Spec (.of (Ω ⊗[D] R))
local notation "π" => Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := D) (A := Ω) (B := R)).toRingHom)
local notation "m" => Spec.map (CommRingCat.ofHom (affineBaseChangeMap D Ω R (G)).toRingHom)
variable {Λ : Type} [CommRing Λ] {p : ℕ} [Fact p.Prime] [CharP (ResidueField D) p]
  (odd : p ≠ 2) (unit : IsUnit (p : Λ))
local notation "N" => ModuleCat.{0} Λ
local notation:max "sec" V:arg => (sheafSections (Scheme.smallEtaleTopology V) (N)).obj (op (baseObject V))

include hR hP centre odd unit in
/-- On the original strict geometric fibre, the pullback of any binary-power
sheaf from the geometric generic member vanishes in degrees above n-k. -/
theorem affineProjectedStrictFibre_zero (F : Sheaf (U).smallEtaleTopology (N)) (a : ℕ)
    (ann : 2^a • 𝟙 F = 0) (d q : ℕ) (dim : ringKrullDim ((K) ⊗[D] R) ≤ ((k+d : ℕ) : WithBot ℕ∞))
    (high : d < q) :
    IsZero (((sec (Spec (.of (T)))).rightDerived q).obj ((arithmeticPullback (m) (N)).obj F)) := by
  let eqv := projectionGenericChartAlgEquiv D (K) k R
  have : Algebra.FiniteType (K) (Aη) := Algebra.FiniteType.equiv inferInstance eqv
  have bound : ringKrullDim (Aη) ≤ ((k+d : ℕ) : WithBot ℕ∞) := by
    rwa [← ringKrullDim_eq_of_ringEquiv eqv.toRingEquiv]
  have van : affineBinaryFactorBound Λ (projectedGenericModelRing (P) (Q) (L) Ξ R) d :=
    parameterProjection_factorBound D k (Aη) odd unit d bound
  let c := geometricChartToProjectedModel D k R B x hP centre
  let g := projectedModelToStrictFibre D k R B hR x hP centre
  let f := (affineBaseChangeMap D Ω R (G)).toRingHom
  exact van (.of (Ω ⊗[D] R)) (.of (T)) (CommRingCat.ofHom c) (CommRingCat.ofHom g) (CommRingCat.ofHom f)
    (CommRingCat.hom_ext (projectedModelToStrictFibre_comp D k R B hR x hP centre))
    (projectedModelToStrictFibre_indEtale D k R B hR x hP centre) F a q ann high

include hR hP centre odd unit in
/-- The same vanishing holds for the actual higher direct-image stalk
from the original geometric generic member to the affine total space. -/
theorem affineProjectedHigherStalk_zero (F : Sheaf (U).smallEtaleTopology (N)) (a : ℕ)
    (ann : 2^a • 𝟙 F = 0) (d q : ℕ) (dim : ringKrullDim ((K) ⊗[D] R) ≤ ((k+d : ℕ) : WithBot ℕ∞))
    (high : d < q) : IsZero ((Scheme.pointSmallEtale x.hom).sheafFiber.obj (((push (π) Λ).rightDerived q).obj F)) := by
  have square := (affineBaseChangeMap_isPullback D Ω R (G)).flip
  rw [show Spec.algebraMap R (G) = strictHenselizationToBase B (Spec (.of R)) hR x from spec_affineStrictGerm B hR x] at square
  let fibre := ((Over.pullback (π)).mapCone (chartOverCone x.hom)).pt
  let e : fibre ≅ Over.mk (m) := strictFibreOverIso B (Spec (.of R)) hR x (π) ≪≫
    (Over.isoMk square.isoPullback square.isoPullback_hom_snd).symm
  let i := (Over.forget (U)).mapIso e.symm
  have comp : i.hom ≫ fibre.hom = (m) := Over.w e.inv
  let h := ((arithmeticPullbackComp (N) i.hom fibre.hom).app F).symm ≪≫
    eqToIso (congrArg (fun v ↦ (arithmeticPullback v (N)).obj F) comp)
  exact (affineProjectedStrictFibre_zero D k R B hR x hP centre odd unit F a ann d q dim high).of_iso
    (strictFibre_qcqsHigherStalk x.hom (π) F q ≪≫ globalSectionsIsoPullback i _ q ≪≫
      ((sec (Spec (.of (T)))).rightDerived q).mapIso h)

end DimensionGrowth.EtaleNearbyCycles
