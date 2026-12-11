/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiPadicComplexResidue
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic

/-! The arithmetic lower bound in the rationality argument: a nonzero
algebraic integer cannot be arbitrarily small at one p-adic embedding
if all its complex conjugates are bounded. -/
@[expose] public noncomputable section
open Finset NumberField
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable (p : ℕ) [Fact p.Prime]

theorem dworkInteger_normProduct (a : ℤ) (live : a≠0) :
    1≤‖(a:ℂ)‖*‖(a:PadicComplex p)‖ := by
  have natCase (n : ℕ) (pos : 0<n) : 1≤(n:ℝ)*‖(n:PadicComplex p)‖ := by
    have h := Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast pos.ne' : (n:ℚ_[p])≠0)
    rw [Padic.valuation_natCast,zpow_neg,zpow_natCast] at h
    have norm : ‖(n:PadicComplex p)‖=‖(n:ℚ_[p])‖ := by simpa using PadicComplex.norm_extends' p (n:ℚ_[p])
    have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [norm,h,←div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_of_dvd pos (pow_multiplicity_dvd p n)
  cases a with
  | ofNat n => simpa using natCase n (by exact_mod_cast (Int.natCast_ne_zero.mp live).bot_lt)
  | negSucc n =>
    rw [show Int.negSucc n= -((n+1:ℕ):ℤ) from rfl]
    simpa only [Int.cast_neg,Int.cast_natCast,norm_neg,Complex.norm_natCast] using natCase (n+1) (by omega)

theorem dworkIntegral_padicNorm {E : Type} [Field E] [CharZero E] (u : E →ₐ[ℚ] PadicComplex p)
    {a : E} (intg : IsIntegral ℤ a) : ‖u a‖≤1 := by
  have h : IsIntegral ℤ (u a) := intg.map (u.restrictScalars ℤ)
  exact (Valuation.integer.integers (NormedField.valuation (K:=PadicComplex p))).mem_of_integral
    (h.tower_top (A:=dworkIntegers p))

theorem dworkIntegral_normProduct {E : Type} [Field E] [NumberField E] (u : E →ₐ[ℚ] PadicComplex p)
    {a : E} (intg : IsIntegral ℤ a) (live : a≠0) :
    1≤(∏ v : E →ₐ[ℚ] ℂ,‖v a‖)*‖u a‖ := by
  classical
  let x : 𝓞 E := ⟨a,intg⟩
  let N := Algebra.norm ℤ x
  have norm : (N:ℚ)=Algebra.norm ℚ a := Algebra.coe_norm_int x
  have nz : N≠0 := fun hn ↦ (Algebra.norm_ne_zero_iff.mpr live) (by rw [←norm,hn,Int.cast_zero])
  have prod (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : (N:K)=∏ v : E →ₐ[ℚ] K,v a := by
    rw [←Algebra.norm_eq_prod_embeddings,←norm]
    simp
  have inf : ‖(N:ℂ)‖=∏ v : E →ₐ[ℚ] ℂ,‖v a‖ := (congrArg (‖·‖) (prod ℂ)).trans (norm_prod ..)
  have finite : ‖(N:PadicComplex p)‖≤‖u a‖ := by
    rw [prod (PadicComplex p),norm_prod,←prod_erase_mul univ (fun v : E →ₐ[ℚ] PadicComplex p ↦ ‖v a‖) (mem_univ u)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ dworkIntegral_padicNorm p v intg)
  have lower := dworkInteger_normProduct p N nz
  rw [←inf]
  exact lower.trans (mul_le_mul_of_nonneg_left finite (norm_nonneg _))

end DimensionGrowth.BettiPhaseGraph
