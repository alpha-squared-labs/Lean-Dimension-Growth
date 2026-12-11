/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkDegreeEstimate

/-! The discrete d-th derivative of the integrated simplex count is
the positive part of one shifted slope. The zero boundary condition at
negative radii determines the integrated count uniquely. -/
@[expose] public noncomputable section
open Finset Filter
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem dworkSimplexMass_nonpos (d : ℕ) {x : ℝ} (h : x≤0) : dworkSimplexMass d x=0 := by
  simp [dworkSimplexMass,Nat.ceil_eq_zero.mpr h,max_eq_right h]

theorem dworkSimplexMass_zero_dim (x : ℝ) : dworkSimplexMass 0 x=max x 0 := by
  unfold dworkSimplexMass
  rw [sum_range_succ']
  simp

theorem dworkSimplexMass_sub (d : ℕ) (x : ℝ) :
    dworkSimplexMass (d+1) x-dworkSimplexMass (d+1) (x-1)=dworkSimplexMass d x := by
  by_cases low : x≤0
  · simp [dworkSimplexMass_nonpos _ low,dworkSimplexMass_nonpos (d+1) (by linarith : x-1≤0)]
  have pos : 0<⌈x⌉₊ := Nat.ceil_pos.mpr (lt_of_not_ge low)
  simp only [dworkSimplexMass,Nat.ceil_sub_one,Nat.sub_add_cancel pos]
  rw [sum_range_succ' (f:=fun j ↦ ((d+1).multichoose j:ℝ)*max (x-j) 0),
    sum_range_succ' (f:=fun j ↦ (d.multichoose j:ℝ)*max (x-j) 0)]
  simp only [Nat.multichoose_succ_succ,Nat.cast_add,Nat.cast_one,add_mul,sum_add_distrib,
    Nat.multichoose_zero_right,Nat.cast_zero,sub_zero,one_mul]
  simp_rw [show ∀ j : ℕ,x-((j:ℝ)+1)=x-1-j by intro j; ring]
  ring

def dworkBackwardDifference (f : ℤ → ℝ) (n : ℤ) := f n-f (n-1)

theorem dworkSimplexMass_difference (d : ℕ) (s : ℝ) :
    dworkBackwardDifference^[d] (fun n : ℤ ↦ dworkSimplexMass d (n-s))=
      fun n : ℤ ↦ max ((n:ℝ)-s) 0 := by
  induction d with
  | zero => simp [dworkSimplexMass_zero_dim]
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    convert ih using 2
    funext n
    simp only [dworkBackwardDifference,Int.cast_sub,Int.cast_one]
    rw [show (n:ℝ)-1-s=n-s-1 by ring,dworkSimplexMass_sub]

private theorem back_eventual {f g : ℤ → ℝ} (h : f=ᶠ[atBot] g) :
    dworkBackwardDifference f=ᶠ[atBot] dworkBackwardDifference g := by
  obtain ⟨n,hn⟩ := eventually_atBot.mp h
  filter_upwards [eventually_le_atBot n] with i hi
  unfold dworkBackwardDifference
  rw [hn i hi,hn (i-1) (by omega)]

theorem dworkBackwardDifference_unique {f g : ℤ → ℝ} (d : ℕ) (base : f=ᶠ[atBot] g)
    (diff : dworkBackwardDifference^[d] f=dworkBackwardDifference^[d] g) : f=g := by
  induction d generalizing f g with
  | zero => simpa using diff
  | succ d ih =>
    simp only [Function.iterate_succ_apply] at diff
    have eqn := ih (back_eventual base) diff
    obtain ⟨N,hN⟩ := eventually_atBot.mp base
    have atN (k : ℕ) : f (N+k)=g (N+k) := by
      induction k with
      | zero => simpa using hN N le_rfl
      | succ k ih =>
        have e := congrFun eqn (N+(k+1:ℕ))
        simp only [dworkBackwardDifference,Nat.cast_add,Nat.cast_one] at e ⊢
        rw [show N+((k:ℤ)+1)-1=N+k by omega,ih] at e
        linarith
    funext n
    by_cases low : n≤N
    · exact hN n low
    · simpa [Int.toNat_of_nonneg (show 0≤n-N by omega)] using atN (n-N).toNat

end DimensionGrowth.BettiPhaseGraph
