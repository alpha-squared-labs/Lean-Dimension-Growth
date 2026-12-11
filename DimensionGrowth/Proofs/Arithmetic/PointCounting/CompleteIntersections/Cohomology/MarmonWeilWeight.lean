/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IotaRealizableSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIDevissage

/-! Specialization of Deligne's Weil II, Theorem 3.3.1, to the
characteristic roots on the actual rational constant tower. -/

public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Module
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [IsProper f]
    (K : Type) [Field K] [Algebra k K] (p q : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^q) (ι : ℚ_[2] →+* ℂ)
/-- The geometric weight theorem of Weil II on the arithmetic scheme. -/
def ArithmeticWeilWeightBound : Prop :=
  LAdicSheaf.SatisfiesWeightBound B 2 K p q card ι X f

variable (F : LAdicSheaf.{0,1} B X 2)
local notation "j" => CompactificationOf.ofProper f
local notation "V" i => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f (j) K F (i : ℤ)
local notation "Fr" i => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X 2 f (j) K p q card F (i : ℤ)
theorem geometricWeightZero_rootNorm (bound : ArithmeticWeilWeightBound B X f K p q card ι)
    (lisse : F.IsLisse) (pointwise : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 f F (p^q) ι 0)
    (realizable : LAdicSheaf.IsIotaRealizable B X 2 f F ι)
    (i : ℕ) [FiniteDimensional ℚ_[2] (V i)] (z : ℂ) (hz : z ∈ ((Fr i).hom.charpoly.map ι).roots) :
    ‖z‖ ≤ (Fintype.card k : ℝ) ^ ((i : ℝ)/2) := by
  have mixed := (show LAdicSheaf.SatisfiesWeightBound B 2 K p q card ι X f from bound) (j) F 0 lisse pointwise realizable (i : ℤ)
  obtain ⟨a, ha, value⟩ := mixed z (Polynomial.mem_roots'.mp hz).2
  rw [value, ← card]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  · have h : (a : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by simpa only [zero_add] using ha : a ≤ (i : ℤ))
    linarith

end DimensionGrowth.Marmon
