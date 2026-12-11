/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiEulerPowerTraces
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseRootCycles
public import Mathlib.RingTheory.PowerSeries.Derivative

/-! The logarithmic derivative of a normalized rational exponential
L-function determines all its positive reciprocal-root power sums. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical PowerSeries
namespace DimensionGrowth.BettiPhaseGraph

private theorem newton_eq_reciprocal (P : ℂ[X]) (p0 : P.coeff 0 = 1) (j : ℕ) :
    phaseNewtonPower P.natDegree P.coeff j = reciprocalPowerSum P j := by
  let d := P.natDegree
  let R : MonicDegreeEq ℂ d := ⟨P.reverse,by
    constructor
    · rw [coeff_reverse,revAt_le le_rfl,Nat.sub_self,p0]
    · intro i hi
      exact coeff_eq_zero_of_natDegree_lt (P.reverse_natDegree_le.trans_lt hi)⟩
  have coeff : monicReverseCoeff R = P.coeff := by
    funext i
    change (if i ≤ d then P.reverse.coeff (d-i) else 0) = P.coeff i
    by_cases h : i ≤ d
    · rw [ite_eq_left h,coeff_reverse,revAt_le (Nat.sub_le ..),Nat.sub_sub_self h]
    · rw [ite_eq_right h,coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
  let roots := P.reverse.roots
  have card : Fintype.card roots = d := by
    rw [Multiset.card_coe,← (IsAlgClosed.splits P.reverse).natDegree_eq_card_roots]
    exact R.natDegree
  let e := Fintype.equivFinOfCardEq card
  let z (i : Fin d) : ℂ := e.symm i
  have split : R.val.map (RingHom.id ℂ) = ∏ i, (Polynomial.X - C (z i)) := calc
    _ = (roots.map (fun a ↦ Polynomial.X-C a)).prod := by
      rw [map_id]
      exact (IsAlgClosed.splits R.val).eq_prod_roots_of_monic R.monic
    _ = ∏ a : roots, (Polynomial.X-C (a:ℂ)) := congrArg Multiset.prod
      (Multiset.map_univ roots (fun a : ℂ ↦ (Polynomial.X-C a : ℂ[X]))).symm
    _ = _ := (e.symm.prod_comp (fun a : roots ↦ Polynomial.X-C (a:ℂ))).symm
  exact (coeff ▸ phaseNewtonPower_eq_sum_roots (RingHom.id ℂ) R z split j).trans
    (e.symm.sum_comp (fun a : roots ↦ (a:ℂ)^j))

private theorem reverseLogDerivative_rec (P : ℂ[X]) (p0 : P.coeff 0 = 1) (r : ℕ) :
    ((r+1:ℕ):ℂ) * P.coeff (r+1) = -reciprocalPowerSum P (r+1) +
       ∑ i : Fin r, P.coeff (r-i.val) * (-reciprocalPowerSum P (i.val+1)) := by
  simp only [← newton_eq_reciprocal P p0,mul_neg,Finset.sum_neg_distrib]
  rw [phaseNewtonPower]
  ring

/-- A polynomial Euler recurrence computes the positive power sums of
the actual reciprocal roots, without padding its degree with zeros. -/
theorem reciprocalPowerSum_of_eulerRec (P : ℂ[X]) (p0 : P.coeff 0 = 1) (S : ℕ → ℂ)
    (euler : ∀ r : ℕ, ((r+1:ℕ):ℂ) * P.coeff (r+1) = S (r+1) +
       ∑ i : Fin r, P.coeff (r-i.val) * S (i.val+1)) (t : ℕ) :
    S (t+1) = -reciprocalPowerSum P (t+1) := by
  induction t using Nat.strong_induction_on with
  | ind r ih =>
    have h := euler r
    simp only [ih _ (Fin.isLt _)] at h
    exact add_right_cancel (h.symm.trans (reverseLogDerivative_rec P p0 r))

/-- Exponential-sum generating series for the logarithmic derivative.
The constant coefficient is the trace over the original finite field. -/
def phaseTraceSeries (S : ℕ → ℂ) : PowerSeries ℂ := PowerSeries.mk (fun n ↦ S (n+1))

theorem phaseTraceSeries_mul_coeff (P : ℂ[X]) (p0 : P.coeff 0 = 1) (S : ℕ → ℂ) (r : ℕ) :
    PowerSeries.coeff r ((P : PowerSeries ℂ) * phaseTraceSeries S) =
      S (r+1) + ∑ i : Fin r, P.coeff (r-i.val)*S (i.val+1) := by
  rw [mul_comm,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [Polynomial.coeff_coe,phaseTraceSeries,PowerSeries.coeff_mk,Nat.sub_self,p0,mul_one]
  rw [add_comm,← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem reverseLogDerivative (P : ℂ[X]) (p0 : P.coeff 0 = 1) :
    (P : PowerSeries ℂ) * phaseTraceSeries (fun n ↦ -reciprocalPowerSum P n) = (P.derivative : PowerSeries ℂ) := by
  ext n
  rw [phaseTraceSeries_mul_coeff P p0,Polynomial.coeff_coe,Polynomial.coeff_derivative,mul_comm]
  simpa only [Nat.cast_add,Nat.cast_one] using (reverseLogDerivative_rec P p0 n).symm

/-- The arithmetic normalization of the rational L-function. It says
that the logarithmic derivative of P/Q is the exponential-sum series. -/
def HasRationalPhaseL (S : ℕ → ℂ) (P Q : ℂ[X]) : Prop :=
  P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧
    (P : PowerSeries ℂ) * (Q : PowerSeries ℂ) * phaseTraceSeries S =
      (P.derivative : PowerSeries ℂ) * (Q : PowerSeries ℂ) - (Q.derivative : PowerSeries ℂ) * (P : PowerSeries ℂ)

theorem HasRationalPhaseL.trace {S : ℕ → ℂ} {P Q : ℂ[X]} (h : HasRationalPhaseL S P Q) (n : ℕ) :
    S (n+1) = reciprocalPowerSum Q (n+1) - reciprocalPowerSum P (n+1) := by
  obtain ⟨p0,q0,eq⟩ := h
  let t (R : ℂ[X]) := phaseTraceSeries (fun n ↦ -reciprocalPowerSum R n)
  have nz (R : ℂ[X]) (h0 : R.coeff 0 = 1) : (R : PowerSeries ℂ) ≠ 0 := by
    intro zero
    have h := congrArg (PowerSeries.coeff 0) zero
    simp only [Polynomial.coeff_coe,h0,map_zero,one_ne_zero] at h
  have diff : phaseTraceSeries S = t P - t Q := by
    apply mul_left_cancel₀ (mul_ne_zero (nz P p0) (nz Q q0))
    rw [eq,← reverseLogDerivative P p0,← reverseLogDerivative Q q0]
    dsimp only [t]
    ring
  have := congrArg (PowerSeries.coeff n) diff
  simpa [t,phaseTraceSeries,sub_eq_add_neg,add_comm] using this

end DimensionGrowth.BettiPhaseGraph
