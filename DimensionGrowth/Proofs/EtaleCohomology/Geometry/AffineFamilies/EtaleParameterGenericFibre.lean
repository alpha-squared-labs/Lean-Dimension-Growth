/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleParameterGeometricConstants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PuncturedDiscreteValuationSpectrum
public import Mathlib.RingTheory.Localization.BaseChange

/-! SGA 7 I, Exposé I, 4.2(ii)(a). Identify base change of the entire
parameter trait to the original geometric generic point with the tensor
product of fraction fields used in the pro-p calculation. -/

@[expose] public noncomputable section
open AlgebraicGeometry
open scoped TensorProduct
namespace DimensionGrowth.EtaleNearbyCycles
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] (k : ℕ)
local notation "K" => FractionRing D
local notation "S" => geometricParameterRing D k
local notation "E" => FractionRing (geometricParameterRing D k)
local notation "Ω" => AlgebraicClosure (FractionRing D)
local instance : Algebra D (S) := ((parameterPolynomialGerm D k).comp MvPolynomial.C).toAlgebra
local instance : Algebra D (E) := ((algebraMap (S) (E)).comp (algebraMap D (S))).toAlgebra
local instance : Algebra D Ω := ((algebraMap (K) Ω).comp (algebraMap D (K))).toAlgebra
attribute [local instance 2100] Algebra.toSMul
local instance : IsScalarTower D (K) Ω :=
  IsScalarTower.of_algebraMap_eq' (R := D) («S» := (K)) (A := Ω) rfl
local instance : IsScalarTower D (S) (E) :=
  IsScalarTower.of_algebraMap_eq' (R := D) («S» := (S)) (A := (E)) rfl
local instance : IsScalarTower D (K) (E) :=
  IsScalarTower.of_algebraMap_eq (R := D) («S» := (K)) (A := (E)) fun r ↦ (parameterGeneric_constant D k r).symm

private theorem fraction_away_uniformizer {T : Type} [CommRing T] [IsDomain T]
    [IsDiscreteValuationRing T] {π : T} (prime : Irreducible π) :
    IsLocalization.Away π (FractionRing T) := by
  have : IsFractionRing T (Localization.Away π) := isFractionRing_localizationAway_of_irreducible T prime
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers π)
    (IsLocalization.algEquiv (nonZeroDivisors T) (Localization.Away π) (FractionRing T))

/-- Inverting the original trait's uniformizer on the actual strict
parameter ring gives exactly its fraction field. -/
theorem parameterGeneric_isPushout : Algebra.IsPushout D (K) (S) (E) := by
  obtain ⟨π,prime⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨_,_,hπ⟩ := geometricParameter_uniformizer D k prime
  have : IsLocalization.Away π (K) := fraction_away_uniformizer prime
  have hs : IsLocalization.Away (algebraMap D (S) π) (E) := fraction_away_uniformizer hπ
  have : IsLocalization (Algebra.algebraMapSubmonoid (S) (Submonoid.powers π)) (E) := by
    simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using hs
  exact (Algebra.IsPushout.comm D (S) (K) (E)).mp (Algebra.isPushout_of_isLocalization (Submonoid.powers π) (K) (S) (E))

/-- Base change of the strict parameter trait along Spec Ω → Spec D
has the same coordinate algebra as the pro-p parameter field. -/
def parameterGeometricGenericFibreEquiv :
    Ω ⊗[D] (S) ≃ₐ[Ω] parameterConstantExtension D k := by
  have := parameterGeneric_isPushout D k
  exact (Algebra.TensorProduct.cancelBaseChange D (K) Ω Ω (S)).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) (Algebra.IsPushout.equiv D (K) (S) (E)))

/-- The identification agrees on pure tensors with the given map of the
strict parameter ring into its fraction field. -/
theorem parameterGeometricGenericFibreEquiv_tmul (x : Ω) (r : S) :
    parameterGeometricGenericFibreEquiv D k (x ⊗ₜ[D] r) = x ⊗ₜ[K] (algebraMap (S) (E) r) := by
  simp [parameterGeometricGenericFibreEquiv, Algebra.IsPushout.equiv_tmul]

end DimensionGrowth.EtaleNearbyCycles
