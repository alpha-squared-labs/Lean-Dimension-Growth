/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiMixedLineClosedPoints
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiRationalPhaseTrace
public import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic

/-! Unconditional arithmetic Euler-degree estimates for the line sections
in Katz, Theorems 10 and 11. All coefficients and characters are over the
given finite field and the trace sequence includes every finite extension. -/
@[expose] public noncomputable section
open Polynomial Finset
open scoped Classical PowerSeries
namespace DimensionGrowth.BettiPhaseGraph
variable {k : Type} [Field k] [Fintype k]
attribute [local instance] monicPhaseFintype

private theorem monicWeight_rational (w : Polynomial k → ℂ)
    (mul : ∀ P Q : Polynomial k, P.Monic → Q.Monic → w (P*Q) = w P * w Q)
    (P : ℂ[X]) (p0 : P.coeff 0 = 1)
    (coeff : ∀ n, P.coeff n = ∑ M : MonicDegreeEq k n, w M.val) :
    HasRationalPhaseL (phaseClosedPointCoeff w) P 1 := by
  refine ⟨p0,by simp,?_⟩
  simp only [Polynomial.coe_one,mul_one,Polynomial.derivative_one,Polynomial.coe_zero,zero_mul,sub_zero]
  ext n
  rw [mul_comm,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.coeff_coe,Polynomial.coeff_derivative,mul_comm]
  simp only [phaseTraceSeries,PowerSeries.coeff_mk,Polynomial.coeff_coe,coeff]
  let A (j : ℕ) := ∑ M : MonicDegreeEq k j, w M.val
  change (∑ j ∈ range (n+1), phaseClosedPointCoeff w (j+1) * A (n-j)) = (↑n+1) * A (n+1)
  have h : ((n+1:ℕ):ℂ)*A (n+1) = ∑ j ∈ Icc 1 (n+1), phaseClosedPointCoeff w j * A (n+1-j) :=
    monicWeight_eulerConvolution w mul (n+1)
  rw [show Icc 1 (n+1) = Ico 1 (n+2) by ext j; simp; omega,Finset.sum_Ico_eq_sum_range] at h
  simpa only [Nat.succ_eq_add_one,show n+2-1=n+1 by omega,Nat.one_add,Nat.add_sub_add_right,Nat.cast_add,Nat.cast_one]
    using h.symm

theorem mixedLine_rationalL (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (nt : χ ≠ 1) (f : Polynomial k) :
    HasRationalPhaseL (phaseClosedPointCoeff (mixedLineWeight ψ χ f)) (mixedLineL ψ χ f) 1 := by
  apply monicWeight_rational _ (mixedLineWeight_mul ψ χ f)
  · rw [mixedLineL_coeff ψ χ nt,mixedLineLCoeff_zero]
  · exact mixedLineL_coeff ψ χ nt f

theorem additiveLine_rationalL (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (f : Polynomial k)
    (good : (f.natDegree:k) ≠ 0) :
    HasRationalPhaseL (phaseClosedPointCoeff (polynomialPhaseWeight ψ f)) (polynomialPhaseL ψ f) 1 := by
  apply monicWeight_rational _ (polynomialPhaseWeight_mul ψ f)
  · rw [polynomialPhaseL_coeff ψ nt f good,polynomialPhaseLCoeff_zero]
  · intro n
    simp only [polynomialPhaseL_coeff ψ nt f good, polynomialPhaseLCoeff,polynomialPhaseWeight_monic]

private theorem linearDenominator (a : ℂ) (S : ℕ → ℂ) (geom : ∀ n : ℕ, S (n+1)=a^(n+1)) :
    HasRationalPhaseL S 1 (1-C a*Polynomial.X) := by
  refine ⟨by simp,by simp,?_⟩
  simp only [Polynomial.coe_one,one_mul,Polynomial.derivative_one,Polynomial.coe_zero,zero_mul,
    Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_C,Polynomial.derivative_X,
    zero_add,mul_one,zero_sub,Polynomial.coe_neg,neg_neg]
  rw [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,sub_mul,one_mul,mul_assoc]
  ext n
  cases n with
  | zero => simp [phaseTraceSeries,geom]
  | succ n => simp [phaseTraceSeries,geom,pow_succ,mul_comm]

private theorem constantLine_trace (ψ : AddChar k ℂ) (c : k) (n : ℕ) :
    phaseClosedPointCoeff (polynomialPhaseWeight ψ (C c)) (n+1) =
      ((Fintype.card k:ℂ)*ψ c)^(n+1) := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let E := FiniteField.Extension k p (n+1)
  let : Fintype E := Fintype.ofFinite E
  have rank : Module.finrank k E = n+1 := FiniteField.finrank_extension k p _
  have card : Fintype.card E = Fintype.card k^(n+1) := by
    simpa only [Nat.card_eq_fintype_card] using FiniteField.natCard_extension k p (n+1)
  rw [← rank,polynomialPhase_closedPointTrace E]
  simp only [aeval_C,Algebra.trace_algebraMap,rank,← nsmul_eq_mul,
    ψ.map_nsmul_eq_pow,Finset.sum_const,Finset.card_univ,card]
  simp [nsmul_eq_mul,mul_pow]

theorem constantLine_rationalL (ψ : AddChar k ℂ) (c : k) :
    HasRationalPhaseL (phaseClosedPointCoeff (polynomialPhaseWeight ψ (C c))) 1
      (1-C ((Fintype.card k:ℂ)*ψ c)*Polynomial.X) :=
  linearDenominator _ _ (constantLine_trace ψ c)

/-- The degree of the rational L-function of an additive line section is
bounded by d+1 even for a constant polynomial. For positive degree the
nontrivial character and degree prime to the characteristic give d−1. -/
theorem additiveLine_eulerDegree (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (f : Polynomial k)
    (large : f.natDegree < ringChar k) :
    ∃ P Q : ℂ[X], HasRationalPhaseL (phaseClosedPointCoeff (polynomialPhaseWeight ψ f)) P Q ∧
      ((P.natDegree:ℤ)-Q.natDegree).natAbs ≤ f.natDegree+1 := by
  by_cases z : f.natDegree = 0
  · have eq := Polynomial.eq_C_of_natDegree_eq_zero z
    refine ⟨1,1-C ((Fintype.card k:ℂ)*ψ (f.coeff 0))*Polynomial.X,?_,?_⟩
    · simpa only [← eq] using constantLine_rationalL ψ (f.coeff 0)
    have bound (a : ℂ) : (1-C a*Polynomial.X).natDegree ≤ 1 :=
      (natDegree_sub_le ..).trans (max_le (by simp) (by simpa using natDegree_C_mul_X_pow_le a 1))
    simpa [z] using bound ((Fintype.card k:ℂ)*ψ (f.coeff 0))
  · have good : (f.natDegree:k) ≠ 0 := fun h ↦
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero z) large) ((CharP.cast_eq_zero_iff k (ringChar k) _).mp h)
    refine ⟨_,1,additiveLine_rationalL ψ nt f good,?_⟩
    simpa using (polynomialPhaseL_degree ψ f).trans (by omega : f.natDegree-1 ≤ f.natDegree+1)

/-- The signed line needs no restriction on the additive degree or character. -/
theorem mixedLine_eulerDegree (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (nt : χ ≠ 1) (f : Polynomial k) :
    ∃ P Q : ℂ[X], HasRationalPhaseL (phaseClosedPointCoeff (mixedLineWeight ψ χ f)) P Q ∧
      ((P.natDegree:ℤ)-Q.natDegree).natAbs ≤ f.natDegree :=
  ⟨_,1,mixedLine_rationalL ψ χ nt f,by simpa using mixedLineL_degree ψ χ f⟩

end DimensionGrowth.BettiPhaseGraph
