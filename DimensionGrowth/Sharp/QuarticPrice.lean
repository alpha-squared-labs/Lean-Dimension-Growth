/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.QuarticCoverHeight
import Mathlib.Tactic

/-! Absorb the ordinary conic term by the other two terms. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane


def price (T h : ℝ) (exc : Bool) :=
  T^(4/3:ℝ)+T^(3/2:ℝ)*h^(-1/8:ℝ)+(if exc then T^(5/3:ℝ) else 0)

theorem regularTerm {u T : ℝ} (hu : 0 ≤ u) (ht : 0 < T) :
    T*u^(1/2:ℝ) ≤ u^2+T^(4/3:ℝ) := by
  rcases le_total u (T^(2/3:ℝ)) with small|large
  · refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu small
      (by norm_num : (0:ℝ) ≤ 1/2)) ht.le).trans_eq ?_
    rw [←Real.rpow_mul ht.le]
    rw [show (2/3:ℝ)*(1/2) = 4/3-1 by norm_num,Real.rpow_sub ht,Real.rpow_one]
    field_simp
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have t : T ≤ u^(3/2:ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) large (by norm_num : (0:ℝ) ≤ 3/2)
      rwa [←Real.rpow_mul ht.le,show (2/3:ℝ)*(3/2) = 1 by norm_num,Real.rpow_one] at h
    refine (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ u^(1/2:ℝ))).trans_eq ?_
    rw [←Real.rpow_add (lt_of_lt_of_le (by positivity) large)]
    norm_num

theorem priceBound {T h u A η : ℝ} (ht : 1 ≤ T) (hh : 1 ≤ h) (hu : 1 ≤ u) (ha : 1 ≤ A)
    (he : 0 < η) (bound : u ≤ A*T^η*(1+factor T h)) (exc : Bool) :
    u^2+T^(4/3:ℝ)+T*u^(if exc then (8/9:ℝ) else 1/2) ≤
      8*A^2*T^(2*η)*price T h exc := by
  have tp := zero_lt_one.trans_le ht
  have hp := zero_lt_one.trans_le hh
  have up := zero_lt_one.trans_le hu
  have v : 1 ≤ A*T^η := one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow ht he.le)
  let W := (A*T^η)^2
  have w : 1 ≤ W := one_le_pow₀ v
  have unit := Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 4/3)
  let R := T^(4/3:ℝ)+T^(3/2:ℝ)*h^(-1/8:ℝ)
  have r : T^(4/3:ℝ) ≤ R := le_add_of_nonneg_right (by positivity)
  have rp := zero_lt_one.trans_le (unit.trans r)
  have cost : u^2 ≤ 2*W*R := calc
    _ ≤ (A*T^η)^2*(1+factor T h)^2 := (pow_le_pow_left₀ up.le bound 2).trans_eq (mul_pow ..)
    _ ≤ W*(2*(1+(factor T h)^2)) := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (1-factor T h)]) (zero_le_one.trans w)
    _ ≤ 2*W*R := by
      have sq : (factor T h)^2 = T^(3/2:ℝ)*h^(-1/8:ℝ) := by
        unfold factor
        rw [mul_pow,←Real.rpow_mul_natCast tp.le,←Real.rpow_mul_natCast hp.le]
        norm_num
      rw [sq]
      dsimp only [R]
      linarith only [mul_le_mul_of_nonneg_left unit (zero_le_one.trans w)]
  have y := r.trans (le_mul_of_one_le_left rp.le w)
  rw [show 8*A^2*T^(2*η) = 8*W by
    dsimp [W]
    rw [mul_pow,←Real.rpow_mul_natCast tp.le]
    push_cast
    rw [mul_comm η]
    ring]
  cases exc
  · simp only [Bool.false_eq_true,↓reduceIte,price,add_zero]
    change _ ≤ 8*W*R
    linarith only [regularTerm up.le tp,cost,y,mul_nonneg (zero_le_one.trans w) rp.le]
  · simp only [↓reduceIte,price]
    change _ ≤ 8*W*(R+T^(5/3:ℝ))
    have upper : u ≤ (2*(A*T^η))*T^(3/4:ℝ) := by
      have f : factor T h ≤ T^(3/4:ℝ) := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hh (by norm_num))
      have t := Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 3/4)
      exact bound.trans ((mul_le_mul_of_nonneg_left
        (add_le_add t f) (zero_le_one.trans v)).trans_eq (by ring))
    have gain : (2*(A*T^η))^(8/9:ℝ) ≤ 2*W :=
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ v (by decide : 2 ≠ 0)) (by norm_num))
    have last : T*u^(8/9:ℝ) ≤ 2*W*T^(5/3:ℝ) := calc
      _ ≤ T*((2*(A*T^η))*T^(3/4:ℝ))^(8/9:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow up.le upper (by norm_num)) tp.le
      _ ≤ T*(2*W*(T^(3/4:ℝ))^(8/9:ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        gcongr
      _ = _ := by
        rw [←Real.rpow_mul tp.le,show (3/4:ℝ)*(8/9) = 5/3-1 by norm_num,Real.rpow_sub tp,Real.rpow_one]
        field_simp
    linarith only [cost,y,last,mul_nonneg (zero_le_one.trans w) rp.le,
      show 0 ≤ W*T^(5/3:ℝ) by positivity]

end DimensionGrowth.SharpPlane
