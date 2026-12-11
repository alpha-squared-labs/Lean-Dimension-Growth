/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineFlagCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionFlags
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! On the simultaneous pivot chart, the graph equations used for
phase restriction describe the given hyperplanes over every extension.
The marked surviving variable is unchanged by the graph isomorphism. -/
@[expose] public noncomputable section
open scoped Matrix BigOperators Classical
open MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
variable {k : Type} [Field k] {c d : ℕ} (A : Matrix (Fin c) (Fin c) k)
  (B : Matrix (Fin c) (Fin d) k) (b : Fin c → k)

/-- The affine forms obtained by solving the pivot block. -/
def solved (i : Fin c) : Poly k d :=
  C ((A⁻¹ *ᵥ b) i) - ∑ j : Fin d, C ((A⁻¹ * B) i j) * X j

theorem solved_degree (i : Fin c) : (solved A B b i).totalDegree ≤ 1 := by
  apply (totalDegree_sub _ _).trans
  apply max_le (by simp)
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

def graphPhase (phase : Poly k (c+d)) (marked : Option (Fin d)) : AffineFlagPhase k d c where
  phase := rename finSumFinEquiv.symm phase
  eliminated := solved A B b
  linear := solved_degree A B b
  marked := marked

variable (E : Type*) [CommRing E] [Algebra k E]
local notation "φ" => algebraMap k E

/-- The rows are the original affine hyperplane equations. -/
def satisfies (x : (Fin c ⊕ Fin d) → E) : Prop :=
  A.map (φ) *ᵥ (x ∘ Sum.inl) + B.map (φ) *ᵥ (x ∘ Sum.inr) = (φ) ∘ b

theorem eval_solved (y : Fin d → E) :
    (fun i ↦ aeval y (solved A B b i)) =
      A⁻¹.map (φ) *ᵥ ((φ) ∘ b - B.map (φ) *ᵥ y) := by
  funext i
  simp only [solved, map_sub, map_sum, map_mul, aeval_C, aeval_X]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, (φ).map_mulVec]
  simp only [Pi.sub_apply]
  congr 1
  have e : (A⁻¹ * B).map (φ) = A⁻¹.map (φ) * B.map (φ) := Matrix.map_mul
  rw [← e]
  rfl

theorem solved_iff (nz : A.det ≠ 0) (x : (Fin c ⊕ Fin d) → E) :
    (∀ i, x (.inl i) = aeval (x ∘ Sum.inr) (solved A B b i)) ↔ satisfies A B b E x := by
  let A' := A.map (φ)
  let C' := A⁻¹.map (φ)
  have ac : A' * C' = 1 := by
    change A.map (φ) * A⁻¹.map (φ) = _
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr nz)]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have ca : C' * A' = 1 := by
    change A⁻¹.map (φ) * A.map (φ) = _
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr nz)]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  change (∀ i, (x ∘ Sum.inl) i = aeval (x ∘ Sum.inr) (solved A B b i)) ↔
      A' *ᵥ (x ∘ Sum.inl) + B.map (φ) *ᵥ (x ∘ Sum.inr) = (φ) ∘ b
  rw [← funext_iff, eval_solved, ← eq_sub_iff_add_eq]
  constructor
  · intro h
    rw [h, Matrix.mulVec_mulVec, ac, Matrix.one_mulVec]
  · intro h
    rw [← h, Matrix.mulVec_mulVec, ca, Matrix.one_mulVec]

theorem graph_locus_iff (E : Type) [Field E] [Algebra k E] (nz : A.det ≠ 0)
    (phase : Poly k (c+d)) (marked : Option (Fin d)) (x : (Fin c ⊕ Fin d) → E) :
    (graphPhase A B b phase marked).locus E x ↔ satisfies A B b E x :=
  solved_iff A B b E nz x

end DimensionGrowth.BettiPhaseGraph.GenericFlag
