/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.MinorProductUpper
import Mathlib.Tactic

/-! The Hilbert-rank interpolation budget for a single smooth plane
residue class. The leading exponent of B is exactly 2/δ. -/

public noncomputable section
open Module
namespace DimensionGrowth

private theorem twice_chooseTwo {m : ℕ} (pos : 0<m) : 2*((m.choose 2:ℕ):ℝ)=(m:ℝ)*(m-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have eq := Nat.add_one_mul_choose_eq k 1
  rw [Nat.choose_one_right] at eq
  have val : ((k:ℝ)+1)*k=(k.succ.choose 2:ℝ)*2 := by exact_mod_cast eq
  push_cast
  linarith only [val]

/-- At interpolation degree δ+u the plane Hilbert rank s satisfies
s−1≥δu. This retains the leading coefficient in the prime threshold. -/
theorem planeHilbertRank_lower (δ u : ℕ) (dTwo : 2≤δ) :
    let t := δ+u; let s := (t+2).choose 2-(t-δ+2).choose 2
    (δ:ℝ)*u+1≤s := by
  intro t s
  have sub : (t-δ+2).choose 2≤(t+2).choose 2 := Nat.choose_le_choose 2 (by omega)
  have small : t-δ=u := by dsimp only [t]; omega
  have a := twice_chooseTwo (m:=t+2) (by omega)
  have b := twice_chooseTwo (m:=u+2) (by omega)
  have d : (2:ℝ)≤δ := by exact_mod_cast dTwo
  dsimp only [s]
  rw [Nat.cast_sub sub,small]
  dsimp [t] at a
  push_cast at a b
  nlinarith only [a,b,d,sq_nonneg (δ:ℝ)]

/-- One prime of norm at least M B^(2/δ) pays for any full smooth
evaluation minor when u≥δ and u≥log B. M depends only on the fixed
number field and the balancing constant. -/
theorem smoothPlane_hilbertPrimeBudget (K : Type) [Field K] [NumberField K] {A : ℝ} (one : 1≤A) :
    ∃ M≥(1:ℝ), ∀ {δ u : ℕ} {B q : ℝ}, 2≤δ → δ≤u → 2≤B → Real.log B≤u →
      M*B^(2/(δ:ℝ))≤q → let t := δ+u; let s := (t+2).choose 2-(t-δ+2).choose 2
      (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<q^(s.choose 2) := by
  let d : ℝ := finrank ℚ K
  let C := 3*Real.log 2*d+Real.log A
  let M := Real.exp (2*C+3)
  have cp : 0≤C := by dsimp [C,d]; positivity [Real.log_nonneg one,Real.log_nonneg (show (1:ℝ)≤2 by norm_num)]
  have mOne : 1≤M := (Real.one_le_exp_iff).mpr (by linarith)
  refine ⟨M,mOne,?_⟩
  intro δ u B q dTwo uBig bTwo uLog bound t s
  have δTwo : (2:ℝ)≤δ := by exact_mod_cast dTwo
  have up : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
  have dp : (0:ℝ)<δ := by linarith
  have uD : (δ:ℝ)≤u := by exact_mod_cast uBig
  have bp : 0<B := by linarith
  have bo : 1≤B := by linarith
  have lb := Real.log_nonneg bo
  have rp := Real.rpow_pos_of_pos bp (2/(δ:ℝ))
  have qp := (mul_pos (zero_lt_one.trans_le mOne) rp).trans_le bound
  have qlog : 2/(δ:ℝ)*Real.log B+2*C+3≤Real.log q := by
    have log := Real.log_le_log (mul_pos (zero_lt_one.trans_le mOne) rp) bound
    rw [Real.log_mul (Real.exp_pos _).ne' rp.ne',Real.log_exp,Real.log_rpow bp] at log
    linarith only [log]
  have lq : 0≤Real.log q := by linarith only [qlog,cp,mul_nonneg (div_nonneg (by norm_num : (0:ℝ)≤2) dp.le) lb]
  have ss : (δ:ℝ)*u+1≤s := planeHilbertRank_lower δ u dTwo
  have sp : (0:ℝ)<s := by linarith only [ss,mul_pos dp up]
  have sf := twice_chooseTwo (m:=s) (by exact_mod_cast sp)
  have te : (t:ℝ)=(δ:ℝ)+u := by exact_mod_cast (show t=δ+u from rfl)
  have tm := evaluationMinor_logFactorial (n:=2) (t:=t) (m:=s) (by omega) (Nat.sub_le _ _)
  have tc : d*Real.log (s.factorial:ℝ)+((t:ℝ)*s)*(Real.log A+Real.log B)≤((t:ℝ)*s)*(C+Real.log B) := by
    have bound := mul_le_mul_of_nonneg_left tm (show 0≤d from Nat.cast_nonneg _)
    dsimp only [C]
    push_cast at bound
    linarith only [bound]
  have enough : 2*(t:ℝ)*(C+Real.log B)<((s:ℝ)-1)*Real.log q := by
    have q1 := mul_le_mul_of_nonneg_left qlog (mul_nonneg dp.le up.le)
    have q2 := mul_le_mul_of_nonneg_right (show (δ:ℝ)*u≤s-1 by linarith only [ss]) lq
    have term : ((δ:ℝ)*u)*(2/(δ:ℝ)*Real.log B)=2*u*Real.log B := by field_simp
    have upp : (δ:ℝ)+u≤δ*u := by nlinarith only [uD,mul_le_mul_of_nonneg_right δTwo up.le]
    have prod := mul_le_mul_of_nonneg_right upp cp
    have slack := mul_le_mul_of_nonneg_left uLog dp.le
    rw [te]
    nlinarith only [q1,q2,term,prod,slack,mul_pos dp up]
  have result : ((t:ℝ)*s)*(C+Real.log B)<(s.choose 2:ℝ)*Real.log q := by
    have eq := congrArg (·*Real.log q) sf
    nlinarith only [mul_lt_mul_of_pos_right enough sp,eq]
  apply (Real.log_lt_log_iff (by positivity [zero_lt_one.trans_le one]) (pow_pos qp _)).mp
  rw [Real.log_mul (by positivity) (by positivity [zero_lt_one.trans_le one]),Real.log_pow,Real.log_pow,
    Real.log_pow,Real.log_mul (zero_lt_one.trans_le one).ne' bp.ne',Nat.cast_mul]
  exact tc.trans_lt result

end DimensionGrowth
