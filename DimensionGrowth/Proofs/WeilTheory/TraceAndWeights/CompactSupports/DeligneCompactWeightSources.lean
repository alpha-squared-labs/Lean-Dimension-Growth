/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticCompactWeights
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonRationalFrobenius
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-! Passage of the arithmetic compact weight bound to signed character
subquotients and to roots occurring on a finite stratification. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Module
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (ι : ℚ_[2] →+* ℂ)

/-- A root on the compact cohomology of an actual arithmetic stratum or
cover in degree at most the specified total degree. -/
inductive CompactWeightSource (i : ℕ) (z : ℂ) : Prop
  | stratum (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
      (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
      (j : CompactificationOf (Over.mk f)) (p e : ℕ) [Fact p.Prime] [CharP k p]
      (card : Fintype.card k = p^e) (hp : 2 ≠ p) (d : ℤ) (le : d ≤ i)
      (root : (arithmeticCompactPolynomial B X f j p e card hp ι (LAdicSheaf.constantSystem B X 2) d).IsRoot z)

theorem CompactWeightSource.weight {i : ℕ} {z : ℂ} (h : CompactWeightSource k ι i z) :
    ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ z ∧ ‖z‖ = residueSize k^((w : ℝ)/2) := by
  cases h with
  | stratum B X f j p e card hp d le root =>
    have spec := constantCompact_spectrum B X f j p e card hp ι d
    have nz : arithmeticCompactPolynomial B X f j p e card hp ι (LAdicSheaf.constantSystem B X 2) d ≠ 0 := by
      let := arithmeticCompact_finite B X f j p e card hp (LAdicSheaf.constantSystem B X 2) d
      exact (LinearMap.charpoly_monic _).map ι |>.ne_zero
    obtain ⟨w,hw,alg,val⟩ := spec.2.1 z ((Polynomial.mem_roots nz).mpr root)
    exact ⟨w,hw.trans le,alg,val⟩

variable {k}
variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (p e : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^e) (hp : 2 ≠ p)
local notation "L" => LAdicSheaf.constantSystem B X 2
local notation "V" d:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j (Alg k) (L) d
local notation "Fr" d:arg => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X 2 f j (Alg k) p e card (L) d

/-- Complex Frobenius on the geometric cohomology of the actual arithmetic stratum. -/
@[expose] def constantCompactFrobenius (d : ℤ) : End ℂ (Marmon.complexCoordinates ι (V d)) :=
  letI := arithmeticCompact_finite B X f j p e card hp (L) d
  Marmon.complexFrobenius ι (Fr d)

local notation "F" d:arg => constantCompactFrobenius ι B X f j p e card hp d

/-- Frobenius-stable subquotients include the geometric signed-character
summand after extending coefficients to the prescribed complex field. -/
theorem compactWeightSource_of_subquotient {i : ℕ} (d : ℤ) (le : d ≤ i)
    (U : Submodule ℂ (Marmon.complexCoordinates ι (V d))) (hU : U ≤ U.comap (F d))
    (W : Submodule ℂ U) (hW : W ≤ W.comap ((F d).restrict hU))
    {z : ℂ} (root : (W.mapQ W ((F d).restrict hU) hW).charpoly.IsRoot z) :
    CompactWeightSource k ι i z := by
  let := arithmeticCompact_finite B X f j p e card hp (L) d
  apply CompactWeightSource.stratum B X f j p e card hp d le
  let : Module.Free ℂ W := Module.Free.of_divisionRing ℂ W
  have d₁ : (W.mapQ W ((F d).restrict hU) hW).charpoly ∣ ((F d).restrict hU).charpoly := by
    rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W ((F d).restrict hU) hW]
    exact dvd_mul_left _ _
  have d₂ : ((F d).restrict hU).charpoly ∣ (F d).charpoly := by
    rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U (F d) hU]
    exact dvd_mul_right _ _
  have h := root.dvd (d₁.trans d₂)
  simpa only [constantCompactFrobenius,Marmon.complexFrobenius_charpoly,arithmeticCompactPolynomial] using h

end DimensionGrowth.Deligne
