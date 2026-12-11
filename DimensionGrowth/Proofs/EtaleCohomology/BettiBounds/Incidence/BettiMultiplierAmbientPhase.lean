/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPolynomialTower
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! The single ambient polynomial for Katz, Lemma 13, in ordinary affine
coordinates. Each equation adds one multiplier variable and at most one
to its total degree. -/
@[expose] public noncomputable section
namespace DimensionGrowth.BettiPhaseGraph
open MvPolynomial
variable {L : Type} [Field L] (S : CommAlgCat.{0} L)

def multiplierCoordinates : (r : ℕ) → MvPolynomial (Fin r) S ≃ₐ[L] multiplierRing S r
  | 0 => (isEmptyAlgEquiv S (Fin 0)).restrictScalars L
  | r+1 => ((finSuccEquiv S r).restrictScalars L).trans (Polynomial.mapAlgEquiv (multiplierCoordinates r))

theorem multiplierCoordinates_C (r : ℕ) (x : S) :
    multiplierCoordinates S r (C x) = multiplierGround S r x := by
  induction r with
  | zero => exact (isEmptyAlgEquiv S (Fin 0)).commutes x
  | succ r ih =>
    change Polynomial.map _ ((finSuccEquiv S r) (C x)) = Polynomial.C _
    rw [show finSuccEquiv S r (C x) = Polynomial.C (C x) from (finSuccEquiv S r).commutes x, Polynomial.map_C]
    exact congrArg Polynomial.C ih

private def linearPolynomial (r : ℕ) (a : Fin r → S) (b : S) : MvPolynomial (Fin r) S :=
  (∑ i, C (a i) * X i) + C b

private theorem split_linearPolynomial (r : ℕ) (a : Fin (r+1) → S) (b : S) :
    finSuccEquiv S r (linearPolynomial S (r+1) a b) =
      Polynomial.C (C (a 0)) * Polynomial.X +
        Polynomial.C (linearPolynomial S r (fun i ↦ a i.succ) b) := by
  have hC (x : S) : finSuccEquiv S r (C x) = Polynomial.C (C x) := (finSuccEquiv S r).commutes x
  simp only [linearPolynomial, map_add, map_sum, map_mul, hC, Fin.sum_univ_succ,
    finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  abel

private theorem coordinates_linearPolynomial (r : ℕ) (a : Fin r → S) (b : S) :
    multiplierCoordinates S r (linearPolynomial S r a b) = multiplierLinearPhase r a b := by
  induction r with
  | zero =>
    simp only [linearPolynomial, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    exact (multiplierCoordinates_C S 0 b).trans rfl
  | succ r ih =>
    change Polynomial.map _ (finSuccEquiv S r _) = Polynomial.C _ * Polynomial.X + Polynomial.C _
    rw [split_linearPolynomial, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_C]
    exact congrArg₂ (· + ·) (congrArg (fun x ↦ Polynomial.C x * Polynomial.X) (multiplierCoordinates_C S r _))
      (congrArg Polynomial.C (ih _))

variable {m r : ℕ}
local notation "P" => MvPolynomial (Fin m) L
/-- The original `m` coordinates and the `r` multiplier coordinates, before
any quotient or change of coefficient field. -/
def multiplierAmbientPhase (a : Fin r → P) (b : P) : MvPolynomial (Fin r ⊕ Fin m) L :=
  (∑ i, rename Sum.inr (a i) * X (Sum.inl i)) + rename Sum.inr b

theorem multiplierAmbientPhase_degree (a : Fin r → P) (b : P) (e : ℕ) (ha : ∀ i, (a i).totalDegree ≤ e) :
    (multiplierAmbientPhase a b).totalDegree ≤ max (e+1) b.totalDegree := by
  apply (totalDegree_add _ _).trans
  apply max_le_max _ (totalDegree_rename_le _ _)
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_rename_le _ _).trans (ha i)) (by simp))

/-- The bounded-degree ambient polynomial is the precise iterated phase
entering the compact direct image. -/
theorem multiplierAmbientPhase_coordinates (a : Fin r → P) (b : P) :
    multiplierCoordinates (.of L P) r (sumAlgEquiv L (Fin r) (Fin m) (multiplierAmbientPhase a b)) =
      multiplierLinearPhase (S := .of L P) r a b := by
  have h (x : P) : sumAlgEquiv L (Fin r) (Fin m) (rename Sum.inr x) = C x :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr (R := L) (Fin r) (Fin m)) x
  simpa only [multiplierAmbientPhase, map_add, map_sum, map_mul, h, sumAlgEquiv_X_inl, linearPolynomial] using
    coordinates_linearPolynomial (.of L P) r a b

section Chart
variable {K : Type} [Field K] (u : MvPolynomial (Fin m) K →+* S)

/-- Evaluate an ordinary polynomial in the original and multiplier variables
on an affine parameter chart. -/
def multiplierAmbientEvaluation (p : MvPolynomial (Fin r ⊕ Fin m) K) : multiplierRing S r :=
  multiplierCoordinates S r (MvPolynomial.map u (sumAlgEquiv K (Fin r) (Fin m) p))

theorem multiplierAmbientEvaluation_phase (a : Fin r → MvPolynomial (Fin m) K) (b : MvPolynomial (Fin m) K) :
    multiplierAmbientEvaluation S u (multiplierAmbientPhase a b) =
      multiplierLinearPhase (S := S) r (fun i ↦ u (a i)) (u b) := by
  have h (x : MvPolynomial (Fin m) K) : sumAlgEquiv K (Fin r) (Fin m) (rename Sum.inr x) = C x :=
    DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr (R := K) (Fin r) (Fin m)) x
  simpa only [multiplierAmbientEvaluation, multiplierAmbientPhase, map_add, map_sum, map_mul,
    h, sumAlgEquiv_X_inl, map_C, map_X, linearPolynomial] using
      coordinates_linearPolynomial S r (fun i ↦ u (a i)) (u b)
end Chart

end DimensionGrowth.BettiPhaseGraph
