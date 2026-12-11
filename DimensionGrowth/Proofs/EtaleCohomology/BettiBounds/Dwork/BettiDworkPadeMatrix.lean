/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPadeCriterion
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Tactic

/-! The Padé determinant of a formal quotient can be computed with
any two representing series whose denominator has constant term one.
All its entries use just the first 2n coefficients. -/
@[expose] public noncomputable section
open PowerSeries Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {R : Type} [CommRing R]

def dworkPadeColumn (H G : PowerSeries R) (n : ℕ) (j : Fin (n+n)) :=
  Sum.elim (fun k : Fin n ↦ H*PowerSeries.X^k.val) (fun k : Fin n ↦ G*PowerSeries.X^k.val)
    (finSumFinEquiv.symm j)

def dworkPadeMatrix (H G : PowerSeries R) (n : ℕ) : Matrix (Fin (n+n)) (Fin (n+n)) R :=
  Matrix.of (fun i j ↦ coeff i.val (dworkPadeColumn H G n j))

def dworkPadeDet (F : PowerSeries R) (n : ℕ) := (dworkPadeMatrix 1 F n).det

def dworkTruncMatrix (H : PowerSeries R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of (fun i j ↦ coeff i.val (H*PowerSeries.X^j.val))

theorem dworkTruncMatrix_coeff (H G : PowerSeries R) (m : ℕ) (i : Fin m) :
    (∑ j : Fin m,dworkTruncMatrix H m i j*coeff j.val G)=coeff i.val (H*G) := by
  classical
  simp only [dworkTruncMatrix,Matrix.of_apply,coeff_mul_X_pow']
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j ≤ i.val then coeff (i.val-j) H else 0)*coeff j G) m,
    mul_comm H G,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have sub : range (i.val+1)⊆range m := range_mono i.isLt
  rw [←sum_subset sub]
  · apply sum_congr rfl
    intro j hj
    simp [show j ≤ i.val by simpa using hj,mul_comm]
  · intro j _ hj
    have high : i.val < j := by simp at hj; omega
    simp [high.not_ge]

theorem dworkTruncMatrix_det (H : PowerSeries R) (h : constantCoeff H=1) (m : ℕ) :
    (dworkTruncMatrix H m).det=1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [dworkTruncMatrix,coeff_mul_X_pow',coeff_zero_eq_constantCoeff,h]
  · intro i j hij
    have lt : i<j := hij
    simp [dworkTruncMatrix,coeff_mul_X_pow',lt.not_ge]

theorem dworkPadeDet_quotient (F H : PowerSeries R) (one : constantCoeff H=1) (n : ℕ) :
    dworkPadeDet F n=(dworkPadeMatrix H (H*F) n).det := by
  have eqn : dworkTruncMatrix H (n+n)*dworkPadeMatrix 1 F n=dworkPadeMatrix H (H*F) n := by
    ext i j
    change (∑ k : Fin (n+n),dworkTruncMatrix H _ i k*coeff k.val (dworkPadeColumn 1 F n j))=_
    rw [dworkTruncMatrix_coeff]
    change coeff i.val (H*dworkPadeColumn 1 F n j)=coeff i.val (dworkPadeColumn H (H*F) n j)
    unfold dworkPadeColumn
    cases finSumFinEquiv.symm j <;> simp [mul_assoc]
  rw [←eqn,Matrix.det_mul,dworkTruncMatrix_det H one,one_mul]
  rfl

end DimensionGrowth.BettiPhaseGraph
