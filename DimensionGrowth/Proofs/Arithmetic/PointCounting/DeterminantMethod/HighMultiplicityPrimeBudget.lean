/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.MinorProductUpper
import Mathlib.Tactic

/-! The degree in Binyamini–Cluckers–Kato's interpolation step may
grow as 3(1+log B). A single dyadic interval of prime ideals pays for
all its archimedean interpolation determinants. -/

public noncomputable section
open NumberField Filter Module
open scoped Classical BigOperators
namespace DimensionGrowth

/-- Archimedean norm budget uniform for interpolation degrees up to three times 1+log B. -/
theorem ternaryInterpolation_logBound (K : Type) [Field K] [NumberField K]
    {A B : ℝ} (aOne : 1≤A) (bTwo : 2≤B) {t : ℕ} (tOne : 1≤t) (small : (t:ℝ)≤3*(1+Real.log B)) :
    let s := (t+2).choose 2
    Real.log ((s.factorial:ℝ)^finrank ℚ K * (A*B)^(t*s)) ≤
      75*(3*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)*(1+Real.log B)^4 := by
  intro s
  let L := 1+Real.log B
  let r : ℝ := finrank ℚ K
  let c := 3*Real.log 2*r+Real.log A
  have ap := zero_lt_one.trans_le aOne
  have bp : 0<B := by linarith
  have la := Real.log_nonneg aOne
  have lb := Real.log_nonneg (show 1≤B by linarith)
  have ltwo : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have one : 1≤L := le_add_of_nonneg_right lb
  have rp : 0≤r := Nat.cast_nonneg _
  have cp : 0≤c := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ltwo) rp) la
  have sBound : (s:ℝ) ≤ 25*L^2 := calc
    (s:ℝ) ≤ ((t:ℝ)+2)^2 := by exact_mod_cast Nat.choose_le_pow (t+2) 2
    _ ≤ (5*L)^2 := pow_le_pow_left₀ (by positivity) (by change (t:ℝ)≤3*L at small; linarith) _
    _ = _ := by ring
  have ts : (t:ℝ)*s≤75*L^3 := (mul_le_mul small sBound (Nat.cast_nonneg _) (by change 0≤3*L; linarith)).trans_eq (by ring)
  have fac := evaluationMinor_logFactorial (n:=2) (m:=s) tOne le_rfl
  have fac' := mul_le_mul_of_nonneg_left fac rp
  have scalar : c+Real.log B ≤ (c+1)*L := by
    have := mul_le_mul_of_nonneg_left one cp
    dsimp [L] at *
    linarith
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_mul ap.ne' bp.ne',Nat.cast_mul]
  change r*Real.log (s.factorial:ℝ)+((t:ℝ)*s)*(Real.log A+Real.log B) ≤ 75*(c+1)*L^4
  calc
    _ ≤ ((t:ℝ)*s)*(c+Real.log B) := by dsimp [c]; push_cast at fac'; linarith only [fac']
    _ ≤ (75*L^3)*((c+1)*L) := mul_le_mul ts scalar (add_nonneg cp lb) (by positivity)
    _ = _ := by ring

/-- For every relative height B at least two there is one dyad with
norms between M(1+log B)^4 and 2M(1+log B)^4. Its norm product pays for
all interpolation degrees between one and 3(1+log B). M depends only
on the field and the given archimedean balancing constant. -/
theorem highMultiplicity_primeBudget (K : Type) [Field K] [NumberField K] (A : ℝ) (aOne : 1≤A) :
    ∃ M≥(2:ℝ), ∀ B : ℝ, 2≤B → let L := 1+Real.log B; let Q := M*L^4
      let S := (primeDyad_finite K Q).toFinset
      A<Q ∧ L<Q ∧ ∀ t : ℕ, 1≤t → (t:ℝ)≤3*L → let s := (t+2).choose 2
        (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s) < ∏ P∈S, (P.absNorm:ℝ) := by
  obtain ⟨x₀,prime⟩ := eventually_atTop.mp (primeDyad_lower K)
  let C := 75*(3*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)
  let M := max (max 2 x₀) (max (A+1) (8*C+1))
  have two : 2≤M := (le_max_left ..).trans (le_max_left ..)
  have xx : x₀≤M := (le_max_right ..).trans (le_max_left ..)
  have bigA : A<M := lt_of_lt_of_le (lt_add_one A) ((le_max_left ..).trans (le_max_right ..))
  have bigC : 8*C<M := lt_of_lt_of_le (lt_add_one _) ((le_max_right ..).trans (le_max_right ..))
  refine ⟨M,two,?_⟩
  intro B hb L Q S
  have lOne : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have lp := zero_lt_one.trans_le lOne
  have mpos : 0<M := by linarith
  have mq : M≤Q := le_mul_of_one_le_right mpos.le (one_le_pow₀ lOne)
  have qOne : 1<Q := by linarith
  have logQ := Real.log_pos qOne
  have lq : L<Q := (le_self_pow₀ lOne (by decide : 4≠0)).trans_lt
    (lt_mul_of_one_lt_left (pow_pos lp 4) (by linarith : 1<M))
  refine ⟨bigA.trans_le mq,lq,?_⟩
  intro t tOne tSmall s
  have arch := ternaryInterpolation_logBound K aOne hb tOne tSmall
  change Real.log ((s.factorial:ℝ)^finrank ℚ K * (A*B)^(t*s)) ≤ C*L^4 at arch
  have n := prime Q (xx.trans mq)
  rw [Set.ncard_eq_toFinset_card _ (primeDyad_finite K Q)] at n
  have lower : Q/8 ≤ (S.card:ℝ)*Real.log Q := by
    have h := (div_le_iff₀ logQ).mp n
    linarith only [h]
  have hh (P) (hP : P∈S) : Q≤(P.absNorm:ℝ) := ((primeDyad_finite K Q).mem_toFinset.mp hP).2.2.1
  have mass : (S.card:ℝ)*Real.log Q ≤ ∑ P∈S, Real.log (P.absNorm:ℝ) := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum
      (s:=S) (f:=fun _ ↦ Real.log Q) (fun P hP ↦ Real.log_le_log (zero_lt_one.trans qOne) (hh P hP))
  have pos (P) (hP : P∈S) : 0<(P.absNorm:ℝ) := (zero_lt_one.trans qOne).trans_le (hh _ hP)
  have product := Real.log_prod (s:=S) (fun P hP ↦ (pos P hP).ne')
  apply (Real.log_lt_log_iff (by positivity) (Finset.prod_pos pos)).mp
  rw [product]
  apply arch.trans_lt (_root_.lt_of_lt_of_le _ (lower.trans mass))
  change C*L^4 < M*L^4/8
  linarith only [mul_lt_mul_of_pos_right bigC (pow_pos lp 4)]

end DimensionGrowth
