/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierBaseCoefficient
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierUnitChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiEquationReduction

/-! Identify the simultaneous equation scheme and the bounded ambient phase
for the finite-equation presentation used by the geometric BETTI estimate. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
variable {L : Type} [Field L] {m : ℕ} (E : Finset (Poly L m))
local notation "P" => CommAlgCat.of L (Poly L m)

def multiplierEquationIndices : E ≃ Fin E.card :=
  Fintype.equivFinOfCardEq (Fintype.card_coe E)

def multiplierEquationFamily (i : Fin E.card) : Poly L m := ((multiplierEquationIndices E).symm i).val

theorem multiplierEquationFamily_range : Set.range (multiplierEquationFamily E) = (E : Set (Poly L m)) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ((multiplierEquationIndices E).symm i).property
  · intro hx
    exact ⟨multiplierEquationIndices E ⟨x,hx⟩, congrArg Subtype.val ((multiplierEquationIndices E).symm_apply_apply ⟨x,hx⟩)⟩

/-- The closed algebra in multiplier elimination is the original unreduced
affine model, with no hypotheses on the generating equations. -/
def multiplierEquationEquiv : equationRing E ≃ₐ[L] multiplierZeroRing E.card P (multiplierEquationFamily E) :=
  (Ideal.quotientEquivAlgOfEq L (congrArg Ideal.span (multiplierEquationFamily_range E).symm)).trans
    (multiplierZeroEquiv P E.card (multiplierEquationFamily E))

theorem multiplierEquationEquiv_coordinate (i : Fin m) :
    multiplierEquationEquiv E (rawCoordinate E i) = multiplierZeroMap E.card P (multiplierEquationFamily E) (X i) :=
  rfl

/-- Restricting the ambient affine model to a coordinate unit chart
preserves the equation scheme when that coordinate is invertible on it. -/
def multiplierEquationUnitChart (i : Fin m) (hu : IsUnit (rawCoordinate E i)) :
    equationRing E ≃ₐ[L] ((Localization.Away (X i : Poly L m)) ⧸
      (equationIdeal E).map (algebraMap (Poly L m) (Localization.Away (X i : Poly L m)))) :=
  multiplierUnitChartEquiv (L := L) (X i) (equationIdeal E) hu

/-- For a coordinate phase of the original finite model, the single ambient
polynomial in `m + E.card` variables has degree at most `e+1`. -/
theorem multiplierEquationPhase_degree (i : Fin m) (e : ℕ) (degree : ∀ p ∈ E, p.totalDegree ≤ e) :
    (multiplierAmbientPhase (multiplierEquationFamily E) (X i)).totalDegree ≤ e+1 := by
  have h (j : Fin E.card) : ((multiplierEquationFamily E) j).totalDegree ≤ e :=
    degree _ ((multiplierEquationIndices E).symm j).property
  exact (multiplierAmbientPhase_degree (multiplierEquationFamily E) (X i) e h).trans (by simp)

end DimensionGrowth.BettiPhaseGraph
