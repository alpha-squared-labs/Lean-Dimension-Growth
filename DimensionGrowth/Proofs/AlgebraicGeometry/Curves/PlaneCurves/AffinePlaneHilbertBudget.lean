/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.SmoothPlaneHilbertBudget
import Mathlib.Tactic

/-! Exact B^(1/δ) prime norm threshold for affine plane curves.
The weighted determinant is compared with the projective budget at
height exp(2δ) sqrt(B). -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- For standard affine columns the binomial valuation pays for the
true degree sum with a prime of norm M_K B^(1/δ). -/
theorem smoothAffinePlane_hilbertPrimeBudget (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ), ∀ {δ u : ℕ} {B q : ℝ}, 2≤δ → δ≤u → 2≤B → 2*(δ:ℝ)+Real.log B≤u →
      M*B^(1/(δ:ℝ))≤q → let t := δ+u; let s := (t+2).choose 2-(t-δ+2).choose 2
      ∀ w : ℕ, (w:ℝ)≤δ*(t:ℝ)*(t+1)/2 →
        (s.factorial:ℝ)^finrank ℚ K*B^w<q^(s.choose 2) := by
  obtain ⟨D,dOne,projective⟩ := smoothPlane_hilbertPrimeBudget K (A:=1) le_rfl
  let M := D*Real.exp 4
  refine ⟨M,one_le_mul_of_one_le_of_one_le dOne ((Real.one_le_exp_iff).mpr (by norm_num)),?_⟩
  intro δ u B q two big bTwo scale bound t s w total
  let T := Real.exp (Real.log B/2+2*(δ:ℝ))
  have bp : 0<B := by linarith
  have bo : 1≤B := by linarith
  have lb := Real.log_nonneg bo
  have dp : (0:ℝ)<δ := by exact_mod_cast (show 0<δ by omega)
  have du : (δ:ℝ)≤u := by exact_mod_cast big
  have dt : (2:ℝ)≤δ := by exact_mod_cast two
  have lt : Real.log T=Real.log B/2+2*(δ:ℝ) := Real.log_exp _
  have twoT : 2≤T := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp
    (by linarith only [Real.log_le_self (by norm_num : (0:ℝ)≤2),lb,dt])
  have uLog : Real.log T≤u := by rw [lt]; linarith only [lb,scale]
  have formula : T^(2/(δ:ℝ))=Real.exp 4*B^(1/(δ:ℝ)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _) _,lt,Real.rpow_def_of_pos bp _,←Real.exp_add]
    congr 1
    field_simp
    <;> ring
  have prime := projective two big twoT uLog
    (show D*T^(2/(δ:ℝ))≤q by simpa only [formula,←mul_assoc] using bound)
  rw [one_mul] at prime
  have ss : (δ:ℝ)*u+1≤s := planeHilbertRank_lower δ u two
  have sd : (δ:ℝ)*u≤s := by linarith only [ss]
  have et : (t:ℝ)=δ+u := by exact_mod_cast (show t=δ+u from rfl)
  have tp : 0≤(t:ℝ) := Nat.cast_nonneg _
  have sp : 0≤(s:ℝ) := Nat.cast_nonneg _
  have cost : (w:ℝ)≤(t:ℝ)*s/2+2*(s:ℝ)*δ := by
    have e : (δ:ℝ)*t*(t+1)=t*(δ*u)+t*δ*(δ+1) := by rw [et]; ring
    have cap : (t:ℝ)*δ*(δ+1)≤(2*(u:ℝ))*δ*(2*δ) := mul_le_mul
      (mul_le_mul_of_nonneg_right (by linarith only [et,du]) dp.le)
      (by linarith only [dt]) (by positivity) (by positivity)
    nlinarith only [total,e,cap,mul_le_mul_of_nonneg_left sd tp,mul_le_mul_of_nonneg_right sd dp.le]
  have order : (w:ℝ)*Real.log B≤((t:ℝ)*s)*Real.log T := by
    have lB : Real.log B≤(t:ℝ) := by linarith only [scale,dp,et]
    have extra := mul_le_mul_of_nonneg_left lB
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) sp) dp.le)
    rw [lt]
    nlinarith only [mul_le_mul_of_nonneg_right cost lb,extra]
  have width : B^w≤T^(t*s) :=
    (Real.log_le_log_iff (pow_pos bp _) (pow_pos (Real.exp_pos _) _)).mp (by
    simpa only [Real.log_pow,Nat.cast_mul] using order)
  exact (mul_le_mul_of_nonneg_left width (by positivity)).trans_lt prime

end DimensionGrowth
