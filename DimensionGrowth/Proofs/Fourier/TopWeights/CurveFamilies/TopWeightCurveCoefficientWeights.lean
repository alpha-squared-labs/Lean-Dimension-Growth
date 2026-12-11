/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightCoefficientUnitSpectrum
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveWeightEndTrace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticCompactWeights

/-! Compact Frobenius weights over a finite extension of ℚ₂. The local
hypothesis is imposed separately at every extension of the fixed embedding. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (p n : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)
  (E : Type) [Field E] [Algebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E] {d : ℕ}
  (b : Module.Basis (Fin d) ℚ_[2] E) {r : ℕ}
  (σ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E) (ct : Continuous (restrictScalarsRep b σ))
  (ι : ℚ_[2] →+* ℂ) (θ : E →+* ℂ) (agree : ∀ c, θ (algebraMap ℚ_[2] E c) = ι c)
local notation "Fr" y:arg => geometricFrobeniusFamily f x y
local notation "Cσ" τ:arg c:arg => restrictScalarsRepCoefficientSheaf B U x b τ c

/-- The Frobenius polynomial on compact cohomology over its coefficient
field, read in the specified complex embedding. -/
@[expose] def coefficientCompactPolynomial (a : ℤ) : Polynomial ℂ :=
  let C := Cσ σ ct
  letI := C.rationalCohomologyModule f j (Alg k) a E
  haveI := C.rationalCohomologyModule_isScalarTower f j (Alg k) a E (algebraMap_conjIntegralSubring_algebraMap _ _)
  haveI : FiniteDimensional ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf a) := Deligne.arithmeticCompact_finite B U f j p n hcard hp C.toLAdicSheaf a
  haveI : FiniteDimensional E (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf a) := Module.Finite.of_restrictScalars_finite ℚ_[2] E _
  (C.rationalGeometricCompactlySupportedFrobenius f j (Alg k) a E p n hcard).charpoly.map θ

include agree in
/-- For unit-circle spectra at every coefficient embedding the actual
E-linear compact Frobenius in degree a has integral weights at most a. -/
theorem coefficientCompact_rootWeight_of_unitSpectrum
    (unitSphere : ∀ θ' : E →+* ℂ, (∀ c, θ' (algebraMap ℚ_[2] E c) = ι c) →
      ∀ y z, ((σ (Fr y)).val.charpoly.map θ').IsRoot z → ‖z‖ = 1) (a : ℤ) :
    ∀ z : ℂ, (coefficientCompactPolynomial B U f j p n hcard hp x E b σ ct θ a).IsRoot z →
      ∃ u : ℤ, u ≤ a ∧ ‖z‖ = (Fintype.card k : ℝ)^((u : ℝ)/2) := by
  let C := Cσ σ ct
  let ρ := restrictScalarsRep b σ
  let F := LAdicSheaf.representationSheaf B U x ρ ct
  have unitQ (y : closedPoints U.obj) (z : ℂ) (root : ((ρ (Fr y)).val.charpoly.map ι).IsRoot z) :
      ‖z‖ = 1 := by
    obtain ⟨e,he,hz⟩ := (restrictScalarsMatrix_root_iff b (σ (Fr y)).val ι z).mp root
    exact unitSphere e he y z hz
  have localW : IsPointwiseMixedOfWeightLE f x (p^n) ι 0 ρ := fun y z hz ↦
    ⟨0,le_rfl,by simpa using unitQ y z hz⟩
  have mixed := (LAdicSheaf.isPointwiseMixedOfWeightLE_representationSheaf_iff B U 2 f x ρ ct
    (p^n) ι 0).mpr localW
  have realF := LAdicSheaf.isIotaRealizable_representationSheaf B U 2 f x ρ ct
    (unitSpectrum_realizable f x ρ ct ι unitQ)
  let := C.rationalCohomologyModule f j (Alg k) a E
  have := C.rationalCohomologyModule_isScalarTower f j (Alg k) a E (algebraMap_conjIntegralSubring_algebraMap _ _)
  have : FiniteDimensional ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf a) := Deligne.arithmeticCompact_finite B U f j p n hcard hp F a
  have : FiniteDimensional E (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf a) := Module.Finite.of_restrictScalars_finite ℚ_[2] E _
  let T := C.rationalGeometricCompactlySupportedFrobenius f j (Alg k) a E p n hcard
  apply (isCharpolyNormMixedOfWeightLE_restrictScalars_iff T (Fintype.card k) ι a).mp _ θ agree
  intro z hz
  obtain ⟨u,le,abs⟩ := Deligne.arithmeticCompact_rootWeight B U f j p n hcard hp ι F 0
    (LAdicSheaf.representationSheaf_isLisse B U x ρ ct) mixed realF a z hz
  exact ⟨u,by simpa using le,abs⟩

end DimensionGrowth
