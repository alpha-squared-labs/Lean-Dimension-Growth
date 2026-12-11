/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneComplexFrobeniusSpectrum
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantTowerWeights
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticSchemeTrace
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticTrace
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLaumonFibrePurity
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLaumonDegeneration
import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBinaryCurvePurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIAssembly
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicTraceFormulaFinal

/-! Integer weights, with multiplicities, on the actual compact Frobenius
of a separated arithmetic scheme and each Frobenius-stable coefficient summand. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Module
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [hX : IsNoetherian X.obj]
    {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (p e : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^e) (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ)
local notation "V" F:arg i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j (Alg k) F i
local notation "Fr" F:arg i:arg => (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X 2 f j (Alg k) p e card F i).hom
local notation "L" => LAdicSheaf.constantSystem B X 2

include card hp in
/-- Finite dimension for the arithmetic compact group in the very
compactification and cohomological degree used for its characteristic roots. -/
theorem arithmeticCompact_finite (F : LAdicSheaf.{0,1} B X 2) (i : ℤ) :
    FiniteDimensional ℚ_[2] (V F i) :=
  (LAdicSheaf.traceFormula B X 2 f j (Alg k) p e card hp F).1 i

/-- Characteristic polynomial in the prescribed coefficient embedding. -/
@[expose] def arithmeticCompactPolynomial (F : LAdicSheaf.{0,1} B X 2) (i : ℤ) : Polynomial ℂ :=
  letI := arithmeticCompact_finite B X f j p e card hp F i
  (Fr F i).charpoly.map ι

/-- The integer Weil weights for a lisse realizable system of local weights
at most w on a separated scheme of finite type. -/
theorem arithmeticCompact_rootWeight (F : LAdicSheaf.{0,1} B X 2) (w : ℤ)
    (lc : F.IsLisse) (localWeights : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 f F (p^e) ι w)
    (realizable : LAdicSheaf.IsIotaRealizable B X 2 f F ι) (i : ℤ)
    (z : ℂ) (root : (arithmeticCompactPolynomial B X f j p e card hp ι F i).IsRoot z) :
    ∃ u : ℤ, u ≤ w+i ∧ ‖z‖ = (Fintype.card k : ℝ)^((u : ℝ)/2) := by
  let := arithmeticCompact_finite B X f j p e card hp F i
  have bound := LAdicSheaf.satisfiesWeightBound_of_laumonInputs Marmon.laumonFibrePurity
    Marmon.laumonDegeneration (Marmon.geometricBinaryCurvePurity B) (Alg k) p e card hp ι X f
  obtain ⟨u,le,abs⟩ := bound j F w lc localWeights realizable i z root
  exact ⟨u,le,by simpa only [card] using abs⟩

local instance : QuasiSeparatedSpace X.obj := @IsLocallyNoetherian.quasiSeparatedSpace X.obj hX.toIsLocallyNoetherian

theorem constantCompact_rootWeight (i : ℤ) (z : ℂ) (root : (arithmeticCompactPolynomial B X f j p e card hp ι (L) i).IsRoot z) :
    ∃ u : ℤ, u ≤ i ∧ ‖z‖ = (Fintype.card k : ℝ)^((u : ℝ)/2) := by
  simpa only [zero_add] using arithmeticCompact_rootWeight B X f j p e card hp ι (L) 0
    (Marmon.constantTower_isLisse B X) (Marmon.constantTower_pointwiseWeightZero B X f (p^e) ι)
    (Marmon.constantTower_isIotaRealizable B X f ι) i z root

/-- Algebraicity and integer weights for every root, together with its actual
multiplicity and the complex trace of the arithmetic Frobenius. -/
theorem constantCompact_spectrum (i : ℤ) :
    let roots := (arithmeticCompactPolynomial B X f j p e card hp ι (L) i).roots
    roots.card = finrank ℚ_[2] (V (L) i) ∧
    (∀ z ∈ roots, ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ z ∧ ‖z‖ = (Fintype.card k : ℝ)^((w : ℝ)/2)) ∧
    roots.sum = ι (LinearMap.trace ℚ_[2] _ (Fr (L) i)) := by
  let := arithmeticCompact_finite B X f j p e card hp (L) i
  apply complexSpectrum_of_stacksMixed
  exact isCharpolyMixedOfWeightLE_of_forall_norm_eq (Cardinal.mk_le_of_injective ι.injective)
    Fintype.card_pos (fun σ z ↦ constantCompact_rootWeight B X f j p e card hp σ i z) ι

include card hp in
/-- The degree bound for a genuine arithmetic compact group, also for a
singular or disconnected scheme. -/
theorem arithmeticCompact_amplitude (F : LAdicSheaf.{0,1} B X 2) (n : ℕ)
    (dim : topologicalKrullDim X.obj ≤ n) (i : ℤ) (nonzero : Nontrivial (V F i)) :
    0 ≤ i ∧ i ≤ 2*(n : ℤ) := by
  obtain ⟨lo,d,eq,hi⟩ := (LAdicSheaf.traceFormula B X 2 f j (Alg k) p e card hp F).2.1 i nonzero
  have small : d ≤ n := by exact_mod_cast (eq ▸ dim : (d : WithBot ℕ∞) ≤ n)
  exact ⟨lo,by omega⟩

/-- Point count as the signed sum of the very spectra whose integer weights
and dimensions were computed above. -/
theorem constantCompact_pointCount (n : ℕ) (dim : topologicalKrullDim X.obj ≤ n) :
    (Nat.card (EtaleSections f) : ℂ) =
      ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * (arithmeticCompactPolynomial B X f j p e card hp ι (L) i).roots.sum := by
  let T (i : ℤ) := LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X 2 f j (Alg k) p e card (L) i
  have count := Marmon.arithmeticSchemeTrace B X 2 f j (Alg k) p e card hp (L)
  rw [Marmon.constantTower_pointSum] at count
  rw [Marmon.rationalEulerTrace_eq_sum (fun i ↦ V (L) i) T n (arithmeticCompact_amplitude B X f j p e card hp (L) n dim)] at count
  have eq := congrArg ι count
  simpa only [map_natCast,map_sum,map_mul,map_pow,map_neg,map_one,T,
    fun i ↦ (constantCompact_spectrum B X f j p e card hp ι i).2.2] using eq

end DimensionGrowth.Deligne
