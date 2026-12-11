/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Integrated counting of the nonnegative lattice in the additive
case of Adolphson–Sperber (5.2)–(5.16). A Frobenius root of slope
s contributes the same mass with the cutoff translated by s. -/
@[expose] public noncomputable section
open Finset Filter
open scoped Topology
namespace DimensionGrowth.BettiPhaseGraph

/-- Integrated slope count for the lattice of nonnegative d-tuples,
grouped by the sum of the coordinates. -/
def dworkSimplexMass (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (⌈x⌉₊+1),(d.multichoose j:ℝ)*max (x-j) 0

theorem dworkSimplexMass_mono (d : ℕ) : Monotone (dworkSimplexMass d) := by
  intro a b ab
  unfold dworkSimplexMass
  calc
    _ ≤ ∑ j ∈ range (⌈a⌉₊+1),(d.multichoose j:ℝ)*max (b-j) 0 := by
      apply sum_le_sum
      intro j _
      gcongr
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by have := Nat.ceil_mono ab; omega))
      (fun i _ _ ↦ by positivity)

private theorem integratedMultichoose (d n : ℕ) :
    ∑ j ∈ range (n+1),d.multichoose j*(n-j)=(n+d).choose (d+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    simp only [Nat.sub_self,mul_zero,add_zero]
    have more (j : ℕ) (hj : j ∈ range (n+1)) : d.multichoose j*(n+1-j)=
        d.multichoose j*(n-j)+d.multichoose j := by
      have le := mem_range.mp hj
      rw [show n+1-j=n-j+1 by omega,Nat.mul_add,Nat.mul_one]
    rw [sum_congr rfl more,sum_add_distrib,ih,Nat.sum_range_multichoose,Nat.add_right_comm,
      Nat.choose_succ_succ]
    exact Nat.add_comm ..

theorem dworkSimplexMass_nat (d n : ℕ) : dworkSimplexMass d n=((n+d).choose (d+1):ℝ) := by
  unfold dworkSimplexMass
  rw [Nat.ceil_natCast,←integratedMultichoose]
  push_cast
  apply sum_congr rfl
  intro j hj
  have le : j≤n := by simpa using hj
  rw [Nat.cast_sub le,max_eq_left (sub_nonneg.mpr (by exact_mod_cast le))]

private theorem mass_nat_bounds (d n : ℕ) :
    (n:ℝ)^(d+1)≤(d+1).factorial*dworkSimplexMass d n ∧
      (d+1).factorial*dworkSimplexMass d n≤((n:ℝ)+d+1)^(d+1) := by
  rw [dworkSimplexMass_nat]
  have eq : n.ascFactorial (d+1)=(d+1).factorial*(n+d).choose (d+1) := by
    simpa [Nat.add_assoc] using Nat.ascFactorial_eq_factorial_mul_choose' n (d+1)
  have hi : n.ascFactorial (d+1)≤(n+d+1)^(d+1) :=
    (Nat.ascFactorial_le (d+1) (Nat.le_succ n)).trans
      (by simpa [Nat.add_assoc] using Nat.ascFactorial_le_pow_add n (d+1))
  constructor
  · exact_mod_cast eq ▸ Nat.pow_succ_le_ascFactorial n (d+1)
  · exact_mod_cast eq ▸ hi

private theorem mass_bounds (d : ℕ) (x : ℝ) (hx : 1≤x) :
    (x-1)^(d+1)≤(d+1).factorial*dworkSimplexMass d x ∧
      (d+1).factorial*dworkSimplexMass d x≤(x+d+2)^(d+1) := by
  have low := Nat.floor_le (show 0≤x by linarith)
  have high := Nat.le_ceil x
  have lo := (mass_nat_bounds d ⌊x⌋₊).1
  have hi := (mass_nat_bounds d ⌈x⌉₊).2
  constructor
  · calc
      _ ≤ (⌊x⌋₊:ℝ)^(d+1) := by
        gcongr
        linarith [Nat.lt_floor_add_one x]
      _ ≤ _ := lo.trans (mul_le_mul_of_nonneg_left (dworkSimplexMass_mono d low) (by positivity))
  · calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (dworkSimplexMass_mono d high) (by positivity)
      _ ≤ _ := hi
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Nat.ceil_lt_add_one (show 0≤x by linarith)]

/-- With an arbitrary translation of the slope cutoff, the leading
coefficient is independent of the translation. The factorial is kept
in the normalization so that one reciprocal root contributes one unit. -/
theorem dworkSimplexMass_limit (d : ℕ) (c s : ℝ) (hc : 0<c) :
    Tendsto (fun n : ℕ ↦ (d+1).factorial*dworkSimplexMass d (c*n-s)/(n:ℝ)^(d+1)) atTop
      (𝓝 (c^(d+1))) := by
  have lim (t : ℝ) : Tendsto (fun n : ℕ ↦ ((t+c*n)/(n:ℝ))^(d+1)) atTop (𝓝 (c^(d+1))) := by
    simpa using (tendsto_add_mul_div_add_mul_atTop_nhds t 0 c (one_ne_zero (α:=ℝ))).pow (d+1)
  obtain ⟨N,hN⟩ := exists_nat_gt ((1+s)/c)
  have start : 1+s<c*N := by simpa [mul_comm] using (div_lt_iff₀ hc).mp hN
  have bounds {n : ℕ} (hn : N≤n) := mass_bounds d (c*n-s)
    (by have h := mul_le_mul_of_nonneg_left (show (N:ℝ)≤n by exact_mod_cast hn) hc.le; linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (-s-1)) (lim (d+2-s)) ?_ ?_
  · filter_upwards [eventually_ge_atTop N] with n hn
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    convert (bounds hn).1 using 2; ring
  · filter_upwards [eventually_ge_atTop N] with n hn
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    convert (bounds hn).2 using 2; ring

end DimensionGrowth.BettiPhaseGraph
