/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiLineEulerDegree
public import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! The linear mixed Euler polynomial gives the Hasse–Davenport lifting
identity at every finite extension. The nontrivial multiplicative
character is composed with the field norm and the additive one with trace. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth
open BettiPhaseGraph

private theorem linearEuler_trace (P : ℂ[X]) (S : ℕ → ℂ) (h : HasRationalPhaseL S P 1)
    (low : P.natDegree ≤ 1) : ∀ n : ℕ, S (n+1) = -(-S 1)^(n+1) := by
  let a := P.coeff 1
  have shape : P = C a * X + 1 := by simpa only [h.1,C_1,a] using eq_X_add_C_of_natDegree_le_one low
  have series := h.2.2
  rw [shape] at series
  have eq : PowerSeries.X * (PowerSeries.C a * phaseTraceSeries S) + phaseTraceSeries S = PowerSeries.C a := by
    simp only [Polynomial.coe_one, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, derivative_add, derivative_C_mul_X, derivative_one, add_zero,
      one_mul, mul_one, zero_mul, sub_zero, Polynomial.coe_zero, add_mul] at series
    convert series using 1
    ring
  have first := congrArg (PowerSeries.coeff 0) eq
  have value : S 1 = a := by simpa [phaseTraceSeries] using first
  have step (n : ℕ) : S (n+2) = -a*S (n+1) := by
    have rec' := congrArg (PowerSeries.coeff (n+1)) eq
    have zero : a*S (n+1) + S (n+2) = 0 := by
      simpa [phaseTraceSeries,PowerSeries.coeff_succ_X_mul] using rec'
    linear_combination zero
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [step,←value,ih,pow_succ]; ring

theorem gaussSum_normTrace_lift {k : Type} [Field k] [Fintype k] (E : Type) [Field E] [Fintype E]
    [Algebra k E] (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (nt : χ ≠ 1) :
    (∑ x : E, χ (Algebra.norm k x) * ψ (Algebra.trace k E x)) = -(-gaussSum χ ψ)^(Module.finrank k E) := by
  let S := phaseClosedPointCoeff (mixedLineWeight ψ χ Polynomial.X)
  have atField (M : Type) [Field M] [Fintype M] [Algebra k M] :
      S (Module.finrank k M) = ∑ x : M, χ (Algebra.norm k x) * ψ (Algebra.trace k M x) := by
    simpa only [S,Polynomial.aeval_X,mul_comm] using mixedLine_closedPointTrace M ψ χ Polynomial.X
  have first : S 1 = gaussSum χ ψ := by simpa [gaussSum,Algebra.norm_self] using atField k
  have h := linearEuler_trace _ S (mixedLine_rationalL ψ χ nt Polynomial.X) (by simpa using mixedLineL_degree ψ χ (Polynomial.X : k[X]))
  obtain ⟨j,rank⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := k) (M := E)).ne'
  rw [←atField,rank,h,first]

theorem gaussSum_norm_eq_sqrt {k : Type} [Field k] [Fintype k] {ψ : AddChar k ℂ}
    {χ : MulChar k ℂ} (hχ : χ ≠ 1) (hψ : ψ ≠ 1) :
    ‖gaussSum χ ψ‖ = Real.sqrt (Fintype.card k) := by
  have h := gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ)
  rw [← star_gaussSum_eq] at h
  have square := congrArg norm h
  simp only [norm_mul,norm_star,Complex.norm_natCast] at square
  rw [← Real.sqrt_sq (norm_nonneg (gaussSum χ ψ)),sq,square]

end DimensionGrowth
