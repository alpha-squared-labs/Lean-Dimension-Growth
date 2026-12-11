/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.GoodPrimes

/-! The exceptional primes of the strong coefficient-height cutoff for one nonzero certificate and for the
fixed nonzero partial derivative selected on each row of the original matrix. -/

public noncomputable section
open NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

theorem certificate_primeLogLoss (P : Finset (Ideal (Integers K))) (a : Integers K) (ha : a ≠ 0)
    {L : ℝ} (positive : 0 < L) (primes : ∀ I ∈ P, I.IsMaximal ∧ L ≤ I.absNorm) :
    ∑ I ∈ P.filter (fun I ↦ a ∈ I), Real.log I.absNorm / I.absNorm ≤
      Real.log ((Ideal.span {a}).absNorm)/L := by
  let T := P.filter (fun I ↦ a ∈ I)
  have divides (I) (h : I ∈ T) := (Finset.mem_filter.mp h).2
  have inP (I) (h : I ∈ T) := (Finset.mem_filter.mp h).1
  have hp (I) (h : I ∈ T) := primes I (inP I h)
  have normPos (I) (h : I ∈ T) : 0 < (I.absNorm:ℝ) := positive.trans_le (hp I h).2
  have product := certificate_primeNormProduct K T (fun I h ↦ (hp I h).1) a ha divides
  have logBound : (∑ I ∈ T, Real.log I.absNorm) ≤ Real.log ((Ideal.span {a}).absNorm) := calc
    _ = Real.log (∏ I ∈ T, (I.absNorm:ℝ)) := (Real.log_prod (fun I h ↦ (normPos I h).ne')).symm
    _ ≤ _ := Real.log_le_log (Finset.prod_pos fun I h ↦ normPos I h) (by exact_mod_cast product)
  calc
    _ ≤ ∑ I ∈ T, Real.log I.absNorm / L := Finset.sum_le_sum fun I h ↦
      div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (Nat.cast_pos.mp (normPos I h))))
        positive (hp I h).2
    _ = (∑ I ∈ T, Real.log I.absNorm) / L := (Finset.sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right logBound positive.le

/-- At L = log(3B)^2, the sum of the omitted-row counts times log(q)/q
is at most m*A/log(3B), uniformly in the m chosen derivatives. -/
theorem discardedRows_primeLogLoss {m : ℕ} (P : Finset (Ideal (Integers K))) (a : Fin m → Integers K)
    {A B : ℝ} (hB : 2 ≤ B) (hA : 0 ≤ A) (nonzero : ∀ i, a i ≠ 0)
    (sizes : ∀ i, ((Ideal.span {a i}).absNorm:ℝ) ≤ B^A)
    (primes : ∀ I ∈ P, I.IsMaximal ∧ Real.log (3*B)^2 ≤ I.absNorm) :
    ∑ I ∈ P, ((Finset.univ.filter (fun i ↦ a i ∈ I)).card:ℝ)*(Real.log I.absNorm/I.absNorm) ≤
      m*A/Real.log (3*B) := by
  have bp : 0 < B := by linarith
  let l := Real.log (3*B)
  have pos : 0 < l := Real.log_pos (by linarith)
  have logB : Real.log B ≤ l := Real.log_le_log bp (by linarith)
  have per (i : Fin m) : (∑ I ∈ P.filter (fun I ↦ a i ∈ I), Real.log I.absNorm/I.absNorm) ≤ A/l := by
    have loss := certificate_primeLogLoss P (a i) (nonzero i) (pow_pos pos 2) primes
    have normPos : 0 < (((Ideal.span {a i}).absNorm):ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (nonzero i))))
    have bound := Real.log_le_log normPos (sizes i)
    rw [Real.log_rpow bp] at bound
    refine loss.trans ((div_le_div_of_nonneg_right (bound.trans (mul_le_mul_of_nonneg_left logB hA))
      (sq_nonneg l)).trans_eq ?_)
    field_simp
  have swap : (∑ I ∈ P, ((Finset.univ.filter (fun i ↦ a i ∈ I)).card:ℝ)*(Real.log I.absNorm/I.absNorm)) =
      ∑ i, ∑ I ∈ P.filter (fun I ↦ a i ∈ I), Real.log I.absNorm/I.absNorm := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro I _
    rw [← Finset.sum_filter]
    simp
  rw [swap]
  exact (Finset.sum_le_sum (fun i _ ↦ per i)).trans_eq (by simp [mul_div_assoc,l])

end DimensionGrowth
