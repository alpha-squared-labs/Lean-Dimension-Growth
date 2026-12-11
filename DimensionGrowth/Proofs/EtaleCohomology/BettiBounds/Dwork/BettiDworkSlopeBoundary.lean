/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkSlopeDifferences

/-! Initial values and finite differences of the signed root-and-pole
count on integer discs, with arbitrary real slopes and multiplicities. -/
@[expose] public noncomputable section
open Finset Filter
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem dworkSlopeDifference_zero_left {r t : ℕ} (d : ℕ) (a : Fin r → ℝ) (b : Fin t → ℝ) :
    (fun n : ℤ ↦ dworkSlopeDifference d a b n)=ᶠ[atBot] 0 := by
  have low (s : ℝ) : ∀ᶠ n : ℤ in atBot,(n:ℝ)-s≤0 := by
    obtain ⟨z,hz⟩ := exists_int_le s
    filter_upwards [eventually_le_atBot z] with n hn
    exact sub_nonpos.mpr ((show (n:ℝ)≤z by exact_mod_cast hn).trans hz)
  filter_upwards [eventually_all_finset univ |>.mpr (fun i _ ↦ low (a i)),
    eventually_all_finset univ |>.mpr (fun i _ ↦ low (b i))] with n ha hb
  simp [dworkSlopeDifference,fun i ↦ dworkSimplexMass_nonpos d (ha i (mem_univ i)),
    fun i ↦ dworkSimplexMass_nonpos d (hb i (mem_univ i))]

theorem dworkSlopeDifference_backward {r t : ℕ} (d : ℕ) (a : Fin r → ℝ) (b : Fin t → ℝ) :
    dworkBackwardDifference^[d] (fun n : ℤ ↦ dworkSlopeDifference d a b n)=
      fun n : ℤ ↦ (∑ i,max ((n:ℝ)-a i) 0)-(∑ i,max ((n:ℝ)-b i) 0) := by
  induction d with
  | zero => simp [dworkSlopeDifference,dworkSimplexMass_zero_dim]
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    convert ih using 2
    funext n
    unfold dworkBackwardDifference dworkSlopeDifference
    simp only [Int.cast_sub,Int.cast_one]
    have sub {s : ℝ} : dworkSimplexMass (d+1) (n-s)-dworkSimplexMass (d+1) (n-1-s)=dworkSimplexMass d (n-s) := by
      rw [show (n:ℝ)-1-s=n-s-1 by ring,dworkSimplexMass_sub]
    rw [show ∀ x y z w : ℝ,x-y-(z-w)=(x-z)-(y-w) by intros; ring,←sum_sub_distrib,←sum_sub_distrib]
    simp_rw [sub]

end DimensionGrowth.BettiPhaseGraph
