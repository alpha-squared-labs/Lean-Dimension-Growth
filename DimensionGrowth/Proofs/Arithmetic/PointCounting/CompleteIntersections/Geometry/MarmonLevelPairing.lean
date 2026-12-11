/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricTower
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantTowerFibre
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LAdicLevelPairing
import StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTowerReduction

/-! Passing finite-coefficient duality to the actual rational Frobenius
spaces of a proper arithmetic fibre. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.InverseSystem StacksDraft.Perfect
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [IsProper f]
    (K : Type) [Field K] [Algebra k K] (p q : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^q)
local notation "model" => CompactificationOf.ofProper f
local notation "line" => LAdicSheaf.constantSystem B X 2
local notation "level" a => LAdicSheaf.padicLevel B X 2 (line) a
local notation "Hn[" i "," a "]" => (geometricCompactSupportPadicCohomology B X 2 f (model) K (i : ℤ)).obj (level a)
local notation "Fn[" i "," a "]" => canonicalCompactSupportFrobeniusGroup.{0,0} ℤ_[2] f (model) K p q card
  ((padicCoefficientComplex B X 2).obj (level a)) (i : ℤ)
local notation "Hq" i => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f (model) K (line) (i : ℤ)
local notation "Fq" i => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X 2 f (model) K p q card (line) (i : ℤ)
local notation "Hi" i => LAdicSheaf.geometricCompactlySupportedCohomology B X 2 f (model) K (line) (i : ℤ)
local notation "Fi" i => LAdicSheaf.geometricCompactlySupportedFrobenius B X 2 f (model) K p q card (line) (i : ℤ)
local notation "proj[" i "," a "]" => LAdicSheaf.geometricCompactlySupportedCohomologyπ B X 2 f (model) K (line) (i : ℤ) a

/-- Nondegeneracy and the Frobenius multiplier on each finite compact group
of the same constant tower. -/
def ConstantLevelPairings (hi lo multiplier : ℕ) : Prop :=
  ∀ a : ℕ, ∃ ε : (Hn[hi, a]) →+ (Hn[lo, a]) →+ ZMod (2^(a+1)),
    (∀ v, (∀ w, ε v w = 0) → v = 0) ∧ (∀ w, (∀ v, ε v w = 0) → w = 0) ∧
      ∀ v w, ε ((Fn[hi, a]).hom v) ((Fn[lo, a]).hom w) = (multiplier : ZMod (2^(a+1))) * ε v w

/-- Perfect finite-level pairings, with a fixed multiplier, give an
equivariant duality isomorphism of the original rational groups. -/
theorem rationalDuality_of_constantLevels
    (perfect : ∀ a : ℕ, IsPerfect (DerivedCategory.Plus.ι.obj
      (compactSupportFrobeniusCohomology (ZMod (2^(a+1))) f (model) K (LAdicSheaf.levelComplex B X 2 (line) a))))
    (hi lo multiplier : ℕ) (levels : ConstantLevelPairings B X f K p q card hi lo multiplier) :
    ∃ dual : (Hq hi) ≃ₗ[ℚ_[2]] Dual ℚ_[2] (Hq lo),
      ∀ v w, dual ((Fq hi).hom v) ((Fq lo).hom w) = (multiplier : ℚ_[2]) * dual v w := by
  let system (i : ℕ) := LAdicSheaf.geometricLevelCohomologySystemIso B X 2 f (model) K p q card (line)
    (constantTowerLevel_powExact B X) perfect (i : ℤ)
  have finiteH (i : ℕ) : Module.Finite ℤ_[2] (Hi i) := finite_limit_of_iso _ (i : ℤ) (system i)
  let := finiteH hi
  let := finiteH lo
  obtain ⟨u, hu⟩ := exists_eq_pow_smul_of_limit_π_eq_zero_and_pow_smul_mem_range _ (hi : ℤ) (system hi)
  obtain ⟨v, hv⟩ := exists_eq_pow_smul_of_limit_π_eq_zero_and_pow_smul_mem_range _ (lo : ℤ) (system lo)
  have raise {M N : Type 1} [AddCommGroup M] [AddCommGroup N] (π : M →+ N) {a t : ℕ}
      (hat : a ≤ t) (h : ∀ x, ∃ y, π y = (2^a : ℕ) • x) (x : N) : ∃ y, π y = (2^t : ℕ) • x := by
    obtain ⟨y,hy⟩ := h x
    refine ⟨(2^(t-a) : ℕ) • y, ?_⟩
    rw [map_nsmul, hy, smul_smul, ← pow_add, Nat.sub_add_cancel hat]
  choose ε hl hr equiv using levels
  obtain ⟨pair, hpair, hFr⟩ := LAdicPairing.exists_isPerfPair_extendScalars_of_levels
    (Fi hi) (Fi lo) multiplier (max u v)
    (fun a ↦ (proj[hi, a]).hom.toAddMonoidHom) (fun a ↦ (proj[lo, a]).hom.toAddMonoidHom)
    (fun a ↦ (Fn[hi, a]).hom.toAddMonoidHom) (fun a ↦ (Fn[lo, a]).hom.toAddMonoidHom)
    (fun a x ↦ congrArg (fun φ ↦ φ.hom x)
      (LAdicSheaf.geometricCompactlySupportedFrobenius_π B X 2 f (model) K p q card (line) (hi : ℤ) a))
    (fun a x ↦ congrArg (fun φ ↦ φ.hom x)
      (LAdicSheaf.geometricCompactlySupportedFrobenius_π B X 2 f (model) K p q card (line) (lo : ℤ) a))
    (fun a ↦ (hu a).1) (fun a ↦ (hv a).1)
    (fun a ↦ raise _ (le_max_left u v) (hu a).2) (fun a ↦ raise _ (le_max_right u v) (hv a).2)
    ε hl hr equiv
  let rationalPair : (Hq hi) →ₗ[ℚ_[2]] (Hq lo) →ₗ[ℚ_[2]] ℚ_[2] := pair
  let : rationalPair.IsPerfPair := hpair
  exact ⟨rationalPair.toPerfPair, hFr⟩

end DimensionGrowth.Marmon
