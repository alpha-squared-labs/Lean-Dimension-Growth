/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic

/-! Normalization of the p-th roots used in the Artin–Hasse splitting
identity, including the prime two. -/
@[expose] public noncomputable section
open Finset IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

private theorem pow_distance {K : Type} [NormedField K] [IsUltrametricDist K] (z : K) (u : ‖z‖=1)
    (n : ℕ) : ‖1-z^n‖≤‖1-z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 1-z^(n+1)=(1-z^n)+z^n*(1-z) by rw [pow_succ]; ring]
    apply (norm_add_le_max ..).trans
    rw [norm_mul,norm_pow,u,one_pow,one_mul]
    exact max_le ih le_rfl

theorem padicPrimitiveRoot_distance_pow (p : ℕ) [Fact p.Prime] {z : PadicComplex p}
    (prim : IsPrimitiveRoot z p) : ‖z-1‖^(p-1)=(p:ℝ)⁻¹ := by
  let hp := (Fact.out : p.Prime)
  let n := p-1
  have eq : n+1=p := Nat.sub_add_cancel hp.pos
  have root : IsPrimitiveRoot z (n+1) := by rwa [eq]
  have normz := (prim.isOfFinOrder hp.ne_zero).norm_eq_one
  have distance (j : ℕ) (hj : j∈range n) : ‖1-z^(j+1)‖=‖1-z‖ := by
    apply (pow_distance z normz (j+1)).antisymm
    have lt : j+1<p := by have := mem_range.mp hj; omega
    have cp : (j+1).Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) lt)).symm
    have other := prim.pow_of_coprime (j+1) cp
    obtain ⟨i,_,back⟩ := other.eq_pow_of_pow_eq_one prim.pow_eq_one
    simpa only [back] using pow_distance (z^(j+1)) (by simp [norm_pow,normz]) i
  have prod : (∏ j ∈ range n,‖1-z^(j+1)‖)=‖(p:PadicComplex p)‖ := by
    rw [←norm_prod,root.prod_one_sub_pow_eq_order]
    exact congrArg (fun k : PadicComplex p ↦ ‖k‖) (by exact_mod_cast eq)
  rw [prod_congr rfl distance,prod_const,card_range] at prod
  rw [norm_sub_rev]
  exact prod.trans (by simpa using (PadicComplex.norm_extends' p (p:ℚ_[p])).trans (Padic.norm_p (p:=p)))

theorem padicPrimitiveRoot_distance_lt_one (p : ℕ) [Fact p.Prime] {z : PadicComplex p}
    (prim : IsPrimitiveRoot z p) : ‖z-1‖<1 := by
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  by_contra! h
  have := one_le_pow₀ h (n:=p-1)
  rw [padicPrimitiveRoot_distance_pow p prim] at this
  exact (not_le_of_gt (inv_lt_one_of_one_lt₀ hp)) this

end DimensionGrowth.BettiPhaseGraph
