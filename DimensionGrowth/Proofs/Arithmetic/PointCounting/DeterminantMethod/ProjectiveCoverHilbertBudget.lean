/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverLocalOrder
import Mathlib.Algebra.Order.Ring.Pow

/-! Quantitative Hilbert ranks for the precise auxiliary degree. -/

@[expose] public noncomputable section
open scoped BigOperators
namespace DimensionGrowth

private theorem consecutiveHilbertLayers (e k δ : ℕ) :
    (k+δ+(e+1)).choose (e+1) =
      (k+(e+1)).choose (e+1) + ∑ j ∈ Finset.range δ, (k+j+1+e).choose e := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [show k+(δ+1)+(e+1) = (k+δ+(e+1))+1 by omega,Nat.choose_succ_succ,ih,Finset.sum_range_succ]
    rw [show k+δ+1+e = k+δ+(e+1) by omega]
    omega

private theorem hilbertLayerBounds (j e : ℕ) :
    j^e ≤ e.factorial*(j+e).choose e ∧ e.factorial*(j+e).choose e ≤ (j+e)^e := by
  rw [←Nat.descFactorial_eq_factorial_mul_choose]
  refine ⟨?_,Nat.descFactorial_le_pow ..⟩
  exact (Nat.pow_le_pow_left (show j ≤ j+e+1-e by omega) e).trans (Nat.pow_sub_le_descFactorial ..)

private theorem integerHilbertBounds (e δ k : ℕ) :
    let t := k+δ
    let s := (k+(e+1)).choose (e+1)
    let m := (t+(e+1)).choose (e+1)-s
    δ*k^e ≤ e.factorial*m ∧ e.factorial*m ≤ δ*(t+e)^e ∧
      k^(e+1) ≤ (e+1).factorial*s ∧ (e+1)*δ*s ≤ (t+e+1)*m := by
  intro t s m
  have layers : m = ∑ j ∈ Finset.range δ, (k+j+1+e).choose e := by
    dsimp only [m,t,s]
    rw [consecutiveHilbertLayers,Nat.add_sub_cancel_left]
  have sum : e.factorial*m = ∑ j ∈ Finset.range δ, e.factorial*(k+j+1+e).choose e := by
    rw [layers,Finset.mul_sum]
  have least : δ*(k+e).choose e ≤ m := by
    rw [layers]
    calc
      _ = ∑ _ ∈ Finset.range δ, (k+e).choose e := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose _ (by omega)
  have identity : s*(e+1) = (k+e+1)*(k+e).choose e := by
    simpa only [s,show k+(e+1) = k+e+1 by omega] using (Nat.add_one_mul_choose_eq (k+e) e).symm
  refine ⟨?_,?_,(hilbertLayerBounds k (e+1)).1,?_⟩
  · rw [sum]
    calc
      _ = ∑ _ ∈ Finset.range δ, k^e := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ (Nat.pow_le_pow_left (by omega) _).trans ((hilbertLayerBounds (k+j+1) e).1)
  · rw [sum]
    calc
      _ ≤ ∑ _ ∈ Finset.range δ, (t+e)^e := Finset.sum_le_sum fun j hj ↦
        (hilbertLayerBounds (k+j+1) e).2.trans (Nat.pow_le_pow_left (by have := Finset.mem_range.mp hj; dsimp only [t]; omega) _)
      _ = _ := by simp
  · calc
      _ = δ*(s*(e+1)) := by ring
      _ = (k+e+1)*(δ*(k+e).choose e) := by rw [identity]; ring
      _ ≤ (t+e+1)*m := Nat.mul_le_mul (by dsimp only [t]; omega) least

/-- The root of the exact Hilbert rank, the effective coefficient-height
gain and an upper bound for the multiplication rank. All inequalities
are uniform already for t ≥ δ. -/
theorem projectiveHilbertBudget (e δ t : ℕ) (dim : 0 < e) (degree : 0 < δ) (admissible : δ ≤ t) :
    let s := (t-δ+(e+1)).choose (e+1)
    let m := (t+(e+1)).choose (e+1)-s
    let g := (δ:ℝ)^((e:ℝ)⁻¹)
    let D := ((e:ℝ)+1)*(e+δ)
    g*(t-δ:ℝ) ≤ ((e.factorial:ℝ)*m)^((e:ℝ)⁻¹) ∧
      ((t:ℝ)-D)*m ≤ ((e:ℝ)+1)*δ*s ∧
      ((e:ℝ)+1)*δ*s ≤ ((t:ℝ)+e+1)*m ∧ 0 < m := by
  intro s m g D
  let k := t-δ
  have eq : k+δ=t := Nat.sub_add_cancel admissible
  have rel := integerHilbertBounds e δ k
  change δ*k^e ≤ e.factorial*((k+δ+(e+1)).choose (e+1)-s) ∧
    e.factorial*((k+δ+(e+1)).choose (e+1)-s) ≤ δ*(k+δ+e)^e ∧
    k^(e+1) ≤ (e+1).factorial*s ∧ (e+1)*δ*s ≤ (k+δ+e+1)*((k+δ+(e+1)).choose (e+1)-s) at rel
  rw [eq] at rel
  change δ*k^e ≤ e.factorial*m ∧ e.factorial*m ≤ δ*(t+e)^e ∧
    k^(e+1) ≤ (e+1).factorial*s ∧ (e+1)*δ*s ≤ (t+e+1)*m at rel
  have kl : (k:ℝ) = (t:ℝ)-δ := Nat.cast_sub admissible
  have lo : (δ:ℝ)*(k:ℝ)^e ≤ (e.factorial:ℝ)*m := by exact_mod_cast rel.1
  have hi : (e.factorial:ℝ)*m ≤ (δ:ℝ)*((t:ℝ)+e)^e := by exact_mod_cast rel.2.1
  have sLo : (k:ℝ)^(e+1) ≤ ((e:ℝ)+1)*(e.factorial:ℝ)*s := by
    have h := rel.2.2.1
    rw [Nat.factorial_succ] at h
    exact_mod_cast h
  have sHi : ((e:ℝ)+1)*δ*s ≤ ((t:ℝ)+e+1)*m := by exact_mod_cast rel.2.2.2
  have root := Real.rpow_le_rpow (by positivity) lo (inv_nonneg.mpr (Nat.cast_nonneg e))
  rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _),
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) dim.ne'] at root
  have row : 0 < m := by
    have spos : 0 < s := Nat.choose_pos (by omega)
    by_contra! zero
    have bound := rel.2.2.2
    rw [show m=0 by omega,mul_zero] at bound
    exact Nat.not_lt_of_ge bound (Nat.mul_pos (Nat.mul_pos (by omega) degree) spos)
  refine ⟨kl ▸ root,?_,sHi,row⟩
  by_cases pos : 0 ≤ (t:ℝ)-D
  swap
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) (Nat.cast_nonneg m)).trans (by positivity)
  have fp : 0 < (e.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply le_of_mul_le_mul_left (a := (e.factorial:ℝ)) ?_ fp
  have bern := pow_add_mul_le_add_pow (a:=(t:ℝ)+e) (b:=-((e:ℝ)+δ)) (by positivity)
    (by linarith [Nat.cast_nonneg k (α:=ℝ),Nat.cast_nonneg t (α:=ℝ),Nat.cast_nonneg e (α:=ℝ)]) (e+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,show (t:ℝ)+e+-((e:ℝ)+δ) = k by rw [kl]; ring,pow_succ] at bern
  have scale := mul_le_mul_of_nonneg_left hi pos
  have lower : ((t:ℝ)-D)*((t:ℝ)+e)^e ≤ (k:ℝ)^(e+1) := by
    dsimp only [D]
    nlinarith only [bern,mul_nonneg (Nat.cast_nonneg e (α:=ℝ)) (pow_nonneg (by positivity : 0 ≤ (t:ℝ)+e) e)]
  have times := mul_le_mul_of_nonneg_left (lower.trans sLo) (Nat.cast_nonneg δ (α:=ℝ))
  nlinarith only [scale,times]

end DimensionGrowth
