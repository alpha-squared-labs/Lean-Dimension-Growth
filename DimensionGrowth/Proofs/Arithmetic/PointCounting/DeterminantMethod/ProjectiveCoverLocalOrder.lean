/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverMixedOrders
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! The leading constant of the local determinant order in arbitrary
hypersurface dimension, with an explicit error linear in the row count. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem precisionDeficit_linearLower (m W n J : ℕ) :
    (J:ℝ)*m-W*((J+n).choose (n+1):ℝ) ≤
      (∑ j ∈ Finset.range J, (m-W*(j+n).choose n) : ℕ) := by
  have total : ∑ j ∈ Finset.range J, (j+n).choose n = (J+n).choose (n+1) := by
    cases J with
    | zero => simp
    | succ t => simpa only [Nat.succ_add] using Nat.sum_range_add_choose t n
  have totalR : ∑ j ∈ Finset.range J, ((j+n).choose n : ℝ) = ((J+n).choose (n+1):ℝ) := by
    exact_mod_cast total
  rw [Nat.cast_sum]
  calc
    _ = ∑ j ∈ Finset.range J, ((m:ℝ)- W*((j+n).choose n : ℝ)) := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,totalR]
      simp
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (show m ≤ m-W*(j+n).choose n+W*(j+n).choose n by omega)

/-- With m rows and W copies of the n-variable basis, one precision
cut-off already gives the volume constant n/(n+1) times (n!)^(1/n). -/
theorem projectivePrecisionDeficit_lower (m W n : ℕ) (positive : 0 < n) (weight : 0 < W) :
    let A := ((n.factorial:ℝ)*m/W)^((n:ℝ)⁻¹)
    ∃ J : ℕ, (n:ℝ)/(n+1)*(m*A)-(n+1)*m ≤
      (∑ j ∈ Finset.range J, (m-W*(j+n).choose n) : ℕ) := by
  intro A
  have mp : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have wp : 0 < (W:ℝ) := Nat.cast_pos.mpr weight
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr positive
  have fact : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have den : 0 < (n:ℝ)+1 := by positivity
  have ap : 0 ≤ A := Real.rpow_nonneg (div_nonneg (mul_nonneg fact.le mp) wp.le) _
  have identity : (W:ℝ)*A^n = (n.factorial:ℝ)*m := by
    rw [show A^n = (n.factorial:ℝ)*m/W from Real.rpow_inv_natCast_pow (by positivity) positive.ne']
    field_simp
  have cost : (W:ℝ)*(A^(n+1)/((n+1).factorial:ℝ)) = m*A/(n+1) := by
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    linear_combination A*identity
  by_cases high : (n:ℝ) ≤ A
  · let J := ⌊A-n⌋₊
    have right : (J:ℝ)+n ≤ A := by
      have le := Nat.floor_le (sub_nonneg.mpr high); change (J:ℝ) ≤ A-n at le; linarith
    have left : A-n-1 ≤ (J:ℝ) := by
      have lo := Nat.lt_floor_add_one (A-n); change A-n < (J:ℝ)+1 at lo; linarith
    have binom : ((J+n).choose (n+1):ℝ) ≤ A^(n+1)/((n+1).factorial:ℝ) := by
      apply (Nat.choose_le_pow_div (α := ℝ) (n+1) (J+n)).trans
      rw [Nat.cast_add]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) right _) (by positivity)
    refine ⟨J,le_trans ?_ (precisionDeficit_linearLower m W n J)⟩
    calc
      _ = (A-n-1)*m-m*A/(n+1) := by field_simp; ring
      _ = (A-n-1)*m-W*(A^(n+1)/((n+1).factorial:ℝ)) := by rw [cost]
      _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_right left mp) (mul_le_mul_of_nonneg_left binom wp.le)
  · refine ⟨0,?_⟩
    simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero]
    have fraction : (n:ℝ)/(n+1) ≤ 1 := (div_le_one den).mpr (by linarith)
    have small := mul_le_mul_of_nonneg_right fraction (mul_nonneg mp ap)
    have size := mul_le_mul_of_nonneg_left (not_le.mp high).le mp
    nlinarith

/-- The same full-rank projective minor ideal acquires the sharp local
order with W equal to the sum of the occupied residue-class weights. -/
theorem projectiveMixedResidues_order {R k κ : Type} [CommRing R] [IsDedekindDomain R]
    [Field k] [Fintype κ] {n m δ : ℕ} (dim : 0 < n) (red : R →+* k) (surj : Function.Surjective red)
    (np : RingHom.ker red ≠ ⊥) (F : Poly R (n+2)) (hom : F.IsHomogeneous δ) (positive : 0 < δ)
    (nonzero : MvPolynomial.map red F ≠ 0) (large : δ < ringChar k)
    (x : Fin m → Vec R (n+2)) (on : ∀ i, eval (x i) F = 0) (b : κ → Point k (n+2))
    (w : κ → ℕ) (budget : ∀ a, w a = δ ∨ (w a = 1 ∧ ∃ l, eval (b a).rep (pderiv l (MvPolynomial.map red F)) ≠ 0))
    (weight : 0 < ∑ a, w a) (label : Fin m → κ) (repr : ∀ i, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • (b (label i)).rep)
    (t : ℕ) : let W : ℕ := ∑ a, w a
      ∃ v : ℕ, rowMinorIdeal (projectiveChartEvaluation x t) ≤ (RingHom.ker red)^v ∧
        (n:ℝ)/(n+1)*(m*((n.factorial:ℝ)*m/W)^((n:ℝ)⁻¹))-(n+1)*m ≤ v := by
  intro W
  obtain ⟨J,num⟩ := projectivePrecisionDeficit_lower m W n dim weight
  exact ⟨_,projectiveMixedResidues_minorIdeal red surj np F hom positive nonzero large x on b w budget label repr t J,num⟩

end DimensionGrowth
