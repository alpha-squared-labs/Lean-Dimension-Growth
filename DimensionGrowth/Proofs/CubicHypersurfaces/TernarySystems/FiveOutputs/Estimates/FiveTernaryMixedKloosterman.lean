/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryKloostermanPullback
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareProjective

/-! The numerical input for the nonzero residual lies on a single
affine line. Its constant is uniform in the field and all coefficients. -/

public noncomputable section
open NumberField
open scoped Classical
namespace DimensionGrowth

/-- Cancellation in one variable for a Kloosterman pullback twisted by
an additive polynomial. Both characters use the same original finite field. -/
@[expose] def MixedKloostermanBound : Prop :=
  ∃ (p : ℕ) (A : ℝ), ∀ (k : Type) [Field k] [Fintype k], max 3 p<ringChar k →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ P R : Polynomial k,
      (P.natDegree=4 ∨ P.natDegree=6) → P.derivative≠0 → R.natDegree≤3 →
      ‖∑ x : k,ψ (R.eval x)*kloostermanSum ψ 1 (P.eval x)‖≤A*residueSize k

theorem fiveTernary_ruledSums_of_mixedKloosterman (mixed : MixedKloostermanBound) : UniformSquareCentreRuledSums := by
  obtain ⟨p,A,estimate⟩ := mixed
  refine ⟨p,A+3,?_⟩
  intro k _ _ large κ nk a μ δ m d e nd ψ nt
  have char : 3<ringChar k := lt_of_le_of_lt (le_max_left ..) large
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun z ↦ char.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using z)))⟩
  exact fiveTernary_squareChart_of_mixedKloosterman a μ δ κ m d e nd nk ψ nt A (estimate k large ψ nt)

end DimensionGrowth
