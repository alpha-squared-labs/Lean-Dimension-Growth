/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeMinors

/-! The valuations at the other primes in terms of the original degree
cutoff t and the exact number of independent evaluation rows. -/

public noncomputable section
namespace DimensionGrowth

/-- The order of a nonzero ideal is the finite supremum of the exponents whose powers of the given
proper ideal contain it. -/
theorem minorOrder_of_power {R : Type*} [CommRing R] [IsDedekindDomain R]
    {I P : Ideal R} (hI : I ≠ ⊥) (hP : P ≠ ⊤) {x : ℝ}
    (forced : I ≤ P^⌊x⌋₊) : x-1 ≤ ((sSup {i : ℕ | I ≤ P^i} : ℕ):ℝ) := by
  have bounded : BddAbove {i : ℕ | I ≤ P^i} :=
    ⟨multiplicity P I,fun _ h ↦ (Ideal.finiteMultiplicity hP hI).pow_dvd_iff_le_multiplicity.mp
      (Ideal.dvd_iff_le.mpr h)⟩
  have h := (Nat.cast_le (α := ℝ)).mpr (le_csSup bounded forced)
  linarith [Nat.lt_floor_add_one x]

private theorem classError {C q l : ℝ} (hc : 0 ≤ C) (hl : 0 < l) (large : l^2 ≤ q) :
    q+C*Real.sqrt q ≤ q*(1+C/l) := by
  have qp := (sq_nonneg l).trans large
  have big := (Real.le_sqrt hl.le qp).mpr large
  have cost := (mul_le_mul_of_nonneg_right big (Real.sqrt_nonneg q)).trans_eq (Real.mul_self_sqrt qp)
  have h := mul_le_mul_of_nonneg_left cost hc
  apply (le_of_mul_le_mul_right _ hl : _)
  field_simp [hl.ne']
  nlinarith

private theorem remove_classError {M z q a : ℝ} (hM : 0 ≤ M) (hq : 0 < q)
    (ha : 0 ≤ a) (h : M ≤ z*(q*(1+a))) : M/q - a*(M/q) ≤ z := by
  have p : 0 < 1+a := by linarith
  apply le_trans _ ((div_le_iff₀ (mul_pos hq p)).mpr h)
  apply (le_div_iff₀ (mul_pos hq p)).mpr
  field_simp [hq.ne']
  nlinarith [mul_nonneg hM (sq_nonneg a)]

/-- For the exact plane-curve Hilbert rank the leading coefficient is e²/2.
The loss 8t absorbs the constant difference between m and et, including
quartics where m=4t-2. -/
theorem curveMinor_leadingOrder (e t m u : ℕ) (he : e ≤ 4) (ht : 1 ≤ t)
    (rankLo : (e:ℝ)*t-2 ≤ m) (rankHi : (m:ℝ) ≤ 5*t)
    {q C l v : ℝ} (hq : 1 ≤ q) (hl : 0 < l) (hC : 0 ≤ C) (big : l^2 ≤ q)
    (order : let s := (m:ℝ)/(q+C*Real.sqrt q)
             m*s/2-u*s-2*m-1 ≤ v) :
    let M := (e:ℝ)^2/2*t^2
    M/q - (C/l)*(M/q) - (5*t:ℝ)*(u/q) - 19*t ≤ v := by
  intro M
  let a := C/l
  let d := q+C*Real.sqrt q
  let s := (m:ℝ)/d
  have ha : 0 ≤ a := div_nonneg hC hl.le
  have qp : 0 < q := by linarith
  have qd : q ≤ d := le_add_of_nonneg_right (mul_nonneg hC (Real.sqrt_nonneg _))
  have dp := qp.trans_le qd
  have hu : s ≤ (5*t:ℝ)/q :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg m) qp qd).trans (div_le_div_of_nonneg_right rankHi qp.le)
  have e4 : (e:ℝ) ≤ 4 := by exact_mod_cast he
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have square : (e:ℝ)^2*t^2 ≤ (m:ℝ)^2+16*t := by
    have gap : (e:ℝ)*t-m ≤ 2 := by linarith
    by_cases close : (m:ℝ) ≤ e*t
    · have h := mul_le_mul_of_nonneg_right gap (show (0:ℝ) ≤ e*t+m by positivity)
      nlinarith [mul_le_mul_of_nonneg_right e4 (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ e*t) (le_of_not_ge close) 2
      nlinarith
  have dc : d ≤ q*(1+a) := classError hC hl big
  have denom : 1 ≤ q*(1+a) := one_le_mul_of_one_le_of_one_le hq (by linarith)
  have sp : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) dp.le
  have sd : s*d = m := div_mul_cancel₀ _ dp.ne'
  have main : M ≤ ((m:ℝ)*s/2+8*t)*(q*(1+a)) := by
    have h := mul_le_mul_of_nonneg_left dc (show 0 ≤ (m:ℝ)*s/2 by positivity)
    have id : ((m:ℝ)*s/2)*d = (m:ℝ)^2/2 := by linear_combination (m/2:ℝ)*sd
    have lin := le_mul_of_one_le_right (show (0:ℝ) ≤ 8*t by positivity) denom
    dsimp [M]; linarith only [square,h,id,lin]
  have low := remove_classError (M := M) (by dsimp [M]; positivity) qp ha main
  have rows := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg u : (0:ℝ) ≤ u)
  rw [show (u:ℝ)*(5*t/q) = 5*t*(u/q) by ring] at rows
  change (m:ℝ)*s/2-u*s-2*m-1 ≤ v at order
  change M/q-a*(M/q)-_ - _ ≤ v
  linarith only [low,rows,order,rankHi,t1]

/-- The cubic-surface Hilbert rank has m≥3t²/2, so the main term is
sqrt(3)t³ with no loss in its coefficient. -/
theorem surfaceMinor_leadingOrder (t m u : ℕ) (ht : 1 ≤ t)
    (rankLo : 3*(t:ℝ)^2 ≤ 2*m) (rankHi : 2*(m:ℝ) ≤ 9*t^2)
    {q C l v : ℝ} (hq : 1 ≤ q) (hl : 0 < l) (hC : 0 ≤ C) (big : l^2 ≤ q)
    (order : let s := Real.sqrt (2*m/(q^2+C*q^(3/2:ℝ)))
             2/3*m*s-u*s-3*m-1 ≤ v) :
    let M := Real.sqrt 3*t^3
    M/q - (C/l)*(M/q) - (3*t:ℝ)*(u/q) - 15*t^2 ≤ v := by
  intro M
  let d := q^2+C*q^(3/2:ℝ)
  let a := C/l
  let s := Real.sqrt (2*m/d)
  have ha : 0 ≤ a := div_nonneg hC hl.le
  have qp : 0 < q := by linarith
  have powq : q^(3/2:ℝ) = q*Real.sqrt q := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add qp,Real.rpow_one,Real.sqrt_eq_rpow]
  have qd : q^2 ≤ d := le_add_of_nonneg_right (mul_nonneg hC (Real.rpow_nonneg qp.le _))
  have dp := (sq_pos_of_pos qp).trans_le qd
  have sp := Real.sqrt_nonneg (2*m/d)
  have sd : s^2*d = 2*m := by
    dsimp [s]; rw [Real.sq_sqrt (div_nonneg (by positivity) dp.le),div_mul_cancel₀ _ dp.ne']
  have upper : s*q ≤ (3*t:ℝ) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left qd (sq_nonneg s)).trans (sd ▸ (by nlinarith : (s^2*d:ℝ) ≤ (3*t)^2))
  have hu := (le_div_iff₀ qp).mpr upper
  have qa : 0 ≤ q*(1+a) := mul_nonneg qp.le (by linarith)
  have dc : d ≤ (q*(1+a))^2 := calc
    d = q*(q+C*Real.sqrt q) := by dsimp [d]; rw [powq]; ring
    _ ≤ q*(q*(1+a)) := mul_le_mul_of_nonneg_left (classError hC hl big) qp.le
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ q*a by positivity) qa]
  have root : Real.sqrt 3*t ≤ s*(q*(1+a)) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg sp qa)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    exact rankLo.trans (sd.symm.le.trans (mul_le_mul_of_nonneg_left dc (sq_nonneg s)))
  have hcoef : (t:ℝ)^2 ≤ 2/3*m := by linarith
  have main : M ≤ (2/3*m*s)*(q*(1+a)) := by
    calc M = (t:ℝ)^2 * (Real.sqrt 3*t) := by dsimp [M]; ring
         _ ≤ (2/3*m)*(s*(q*(1+a))) :=
           mul_le_mul hcoef root (by positivity) (by positivity)
         _ = _ := by ring
  have low := remove_classError (M := M) (by dsimp [M]; positivity) qp ha main
  have rows := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg u : (0:ℝ) ≤ u)
  rw [show (u:ℝ)*(3*t/q) = 3*t*(u/q) by ring] at rows
  have tsq : (1:ℝ) ≤ (t:ℝ)^2 := one_le_pow₀ (by exact_mod_cast ht)
  change 2/3*m*s-u*s-3*m-1 ≤ v at order
  change M/q-a*(M/q)-_ - _ ≤ v
  linarith only [low,rows,order,rankHi,tsq]

end DimensionGrowth
