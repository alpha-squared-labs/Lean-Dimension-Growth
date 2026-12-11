/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.HighMultiplicityPrimeBudget
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic

/-! Uniform budgets for low-multiplicity residue classes of a plane
curve, with the integral rank of the fixed number field retained. -/

public noncomputable section
open NumberField Module
open scoped Classical BigOperators
namespace DimensionGrowth

/-- The multiplicity lower bound for the valuation dominates the
archimedean determinant uniformly in the degree. -/
theorem lowMultiplicity_normBudget (K : Type) [Field K] [NumberField K] {A B q : ℝ}
    (aOne : 1≤A) (bTwo : 2≤B) (qpos : 0<q)
    (large : 8*(3*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)<Real.log q)
    {δ μ v : ℕ} (degree : 16≤δ) (pos : 0<μ) (small : (μ:ℝ)*(1+Real.log B)≤δ)
    (valuation : let s := (δ+1).choose 2; (s:ℝ)^2/(2*μ)-2*s≤v) :
    let t := δ-1; let s := (δ+1).choose 2
    (s.factorial:ℝ)^finrank ℚ K * (A*B)^(t*s) < q^v := by
  intro t s
  let L := 1+Real.log B
  let r : ℝ := finrank ℚ K
  let c := 3*Real.log 2*r+Real.log A
  have la := Real.log_nonneg aOne
  have lb := Real.log_nonneg (show 1≤B by linarith)
  have lOne : 1≤L := le_add_of_nonneg_right lb
  have lp := zero_lt_one.trans_le lOne
  have rp : 0≤r := Nat.cast_nonneg _
  have cp : 0≤c := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) rp) la
  have d : (16:ℝ)≤δ := by exact_mod_cast degree
  have dp : (0:ℝ)<δ := by linarith
  have mup : (0:ℝ)<μ := by exact_mod_cast pos
  have count : ((δ:ℝ)+1)*δ = s*2 := by
    exact_mod_cast (show (δ+1)*δ=s*2 by simpa [s] using Nat.add_one_mul_choose_eq δ 1)
  have sp : (0:ℝ)<s := by nlinarith only [count,dp,mul_pos (by linarith : 0<(δ:ℝ)+1) dp]
  have sLower : (δ:ℝ)^2 ≤ 2*s := by nlinarith only [count,dp]
  have main : (s:ℝ)*δ*L/4 ≤ (s:ℝ)^2/(2*μ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    change (μ:ℝ)*L≤δ at small
    nlinarith only [mul_le_mul_of_nonneg_left small (mul_nonneg sp.le dp.le),mul_le_mul_of_nonneg_left sLower sp.le]
  have dl : (16:ℝ)≤(δ:ℝ)*L := d.trans (le_mul_of_one_le_right dp.le lOne)
  have vLower : (s:ℝ)*δ*L/8≤v := by
    change (s:ℝ)^2/(2*μ)-2*s ≤ v at valuation
    nlinarith only [main,valuation,mul_nonneg sp.le (sub_nonneg.mpr dl)]
  have tOne : 1≤t := by dsimp only [t]; omega
  have cardEq : (t+2).choose 2=s := by dsimp only [s,t]; congr 1; omega
  have fac := mul_le_mul_of_nonneg_left (evaluationMinor_logFactorial (n:=2) (m:=s) tOne cardEq.ge) rp
  have fac' : r*Real.log (s.factorial:ℝ) ≤ 3*Real.log 2*r*((t:ℝ)*s) := by push_cast at fac; linarith only [fac]
  have scal : c+Real.log B ≤ (c+1)*L := by have h:=mul_le_mul_of_nonneg_left lOne cp; dsimp only [L] at *; linarith
  have ts : (t:ℝ)*s ≤ (δ:ℝ)*s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le δ 1) sp.le
  have qbig : 8*(c+1)<Real.log q := large
  have logq : 0≤Real.log q := by linarith
  apply (Real.log_lt_log_iff (by positivity) (pow_pos qpos _)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
    Real.log_mul (zero_lt_one.trans_le aOne).ne' (by linarith : B≠0),Nat.cast_mul]
  calc
    _ ≤ ((t:ℝ)*s)*(c+Real.log B) := by dsimp only [c,r] at *; linarith only [fac']
    _ ≤ ((δ:ℝ)*s)*((c+1)*L) := mul_le_mul ts scal (add_nonneg cp lb) (mul_nonneg dp.le sp.le)
    _ = ((s:ℝ)*δ*L/8)*(8*(c+1)) := by ring
    _ < ((s:ℝ)*δ*L/8)*Real.log q := mul_lt_mul_of_pos_left qbig (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right vLower logq

/-- Each rational prime below the dyad has at most [K:Q] primes above
it. Thus the number of ideals is O_K(Q), with an explicit bound. -/
theorem planeInterpolation_primeCount (K : Type) [Field K] [NumberField K] {Q : ℝ} (qpos : 0≤Q) :
    ((primeDyad K Q).ncard:ℝ) ≤ 2*Q*finrank ℤ (𝓞 K) := by
  let S := (primeDyad_finite K Q).toFinset
  let rat (P : Ideal (𝓞 K)) := (P.under ℤ).absNorm
  let T := Finset.Icc 1 ⌊2*Q⌋₊
  have original (P) (hP : P∈S) := (primeDyad_finite K Q).mem_toFinset.mp hP
  have lands (P) (hP : P∈S) : rat P∈T := by
    obtain ⟨np,prime,_,upper⟩ := original P hP
    let _ : P.IsPrime := prime
    let _ : NeZero P := ⟨np⟩
    have hp : (rat P).Prime := Nat.absNorm_under_prime P
    have exp : (rat P)^P.inertiaDeg ℤ=P.absNorm := Ideal.absNorm_pow_inertiaDeg (P.under ℤ) P
    have le : rat P ≤ P.absNorm := (Nat.le_self_pow (P.inertiaDeg_pos ℤ).ne' _).trans_eq exp
    exact Finset.mem_Icc.mpr ⟨hp.one_lt.le,Nat.le_floor ((Nat.cast_le (α:=ℝ).mpr le).trans upper)⟩
  have bound : S.card ≤ T.card*finrank ℤ (𝓞 K) := by
    rw [Finset.card_eq_sum_card_fiberwise lands]
    simpa [rat] using Finset.sum_le_sum (s:=T)
      (fun p _ ↦ primeIdeal_fiber_card K S (fun P hP ↦ (original P hP).2.1) p)
  rw [Set.ncard_eq_toFinset_card _ (primeDyad_finite K Q)]
  exact (show (S.card:ℝ)≤(T.card:ℝ)*finrank ℤ (𝓞 K) by exact_mod_cast bound).trans
    (mul_le_mul_of_nonneg_right (by simpa [T,Nat.card_Icc] using Nat.floor_le (show 0≤2*Q by linarith)) (Nat.cast_nonneg _))

/-- The total projective residue classes are q²+q+1, including points
at infinity and singular points on any reduction. -/
theorem planeInterpolation_residueClasses (k : Type) [Field k] [Fintype k] :
    Nat.card (Point k 3)=(Fintype.card k)^2+Fintype.card k+1 := by
  rw [Projectivization.card_of_finrank k _ (finrank_fin_fun k),Nat.card_eq_fintype_card]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one]
  omega

end DimensionGrowth
