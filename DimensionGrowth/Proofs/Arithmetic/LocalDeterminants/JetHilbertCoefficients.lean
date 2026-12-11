/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeMatrix

/-! Exact coefficients of log T and log M for the surface and the plane curves in the strong
coefficient-height cutoff, including the lower-order terms used uniformly as t varies. -/

public noncomputable section
namespace DimensionGrowth

@[expose] def jetBoxCoefficient (r e t : ℕ) : ℝ :=
  (r*(t+r).choose (r+1):ℕ) - ((r*(t-e+r).choose (r+1):ℕ):ℝ) - (e:ℝ)*(t-e+r).choose r

private theorem countTwo (u : ℕ) : (((u+2).choose 2:ℕ):ℝ) = ((u:ℝ)+1)*(u+2)/2 := by
  have h := Nat.add_one_mul_choose_eq (u+1) 1
  rw [Nat.choose_one_right] at h
  have eq : ((u:ℝ)+2)*(u+1) = ((u+2).choose 2:ℝ)*2 := by exact_mod_cast h
  linarith only [eq]

private theorem countThree (u : ℕ) : (((u+3).choose 3:ℕ):ℝ) = ((u:ℝ)+1)*(u+2)*(u+3)/6 := by
  have eq : ((u:ℝ)+3)*((u+2).choose 2:ℝ) = ((u+3).choose 3:ℝ)*3 := by
    exact_mod_cast Nat.add_one_mul_choose_eq (u+2) 2
  rw [countTwo] at eq
  linarith only [eq]

private theorem nextCount (u r : ℕ) :
    (((u+r).choose (r+1):ℕ):ℝ) = ((u+r).choose r:ℝ)*u/((r:ℝ)+1) := by
  apply (eq_div_iff (by positivity : (r:ℝ)+1 ≠ 0)).mpr
  have h := Nat.choose_succ_right_eq (u+r) r
  rw [Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem surfaceJet_hilbertCoefficients (t : ℕ) (ht : 3 ≤ t) :
    jetBoxCoefficient 3 3 t = (t:ℝ)*(t+1)*(2*t+1)/2 ∧
    (((t-3+3).choose 3:ℕ):ℝ) = (t:ℝ)*(t-1)*(t-2)/6 := by
  simp only [jetBoxCoefficient,Nat.cast_mul,Nat.cast_ofNat,nextCount t 3,nextCount (t-3) 3,
    countThree,Nat.cast_sub ht,Nat.cast_ofNat]
  constructor <;> ring

theorem curveJet_hilbertCoefficients (e t : ℕ) (ht : e ≤ t) :
    jetBoxCoefficient 2 e t = (e:ℝ)*t*(t+1)/2 - e*(e-1:ℝ)*(e-2:ℝ)/6 ∧
    (((t-e+2).choose 2:ℕ):ℝ) = ((t:ℝ)-e+1)*(t-e+2)/2 := by
  simp only [jetBoxCoefficient,Nat.cast_mul,Nat.cast_ofNat,nextCount t 2,nextCount (t-e) 2,
    countTwo,Nat.cast_sub ht]
  constructor
  · ring
  · trivial

/-- Bounds on every error discarded when replacing the exact two Hilbert
coefficients by their leading terms. All constants cover e = 2,3,4. -/
theorem jetHilbert_leadingBounds {r e t : ℕ} (shape : (r=3 ∧ e=3) ∨ (r=2 ∧ 2≤e ∧ e≤4))
    (ht : e ≤ t) :
    let s := (t-e+r).choose r
    let m := (t+r).choose r-s
    let a : ℝ := if r=3 then 1 else (e:ℝ)/2
    let b : ℝ := if r=3 then 1/6 else 1/2
    jetBoxCoefficient r e t ≤ a*t^r + 4*t^(r-1) ∧
      b*t^r-4*t^(r-1) ≤ s ∧ (s:ℝ) ≤ 3*t^r ∧ (m:ℝ) ≤ 5*t^(r-1) := by
  have rank := (otherPrime_rankBounds shape ht).2.2.2.2
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,lo,hi⟩
  · have h := surfaceJet_hilbertCoefficients t ht
    have tp : (3:ℝ) ≤ t := by exact_mod_cast ht
    refine ⟨?_,?_,?_,rank⟩ <;> simp only [ite_true,Nat.reduceSub,h.1,h.2] <;>
      nlinarith only [tp,sq_nonneg (t:ℝ),mul_nonneg (sub_nonneg.mpr tp) (Nat.cast_nonneg t (α := ℝ)),
        pow_nonneg (Nat.cast_nonneg t (α := ℝ)) 3]
  · have h := curveJet_hilbertCoefficients e t ht
    have tp : (e:ℝ) ≤ t := by exact_mod_cast ht
    have lo' : (2:ℝ) ≤ e := by exact_mod_cast lo
    have hi' : (e:ℝ) ≤ 4 := by exact_mod_cast hi
    have t0 := Nat.cast_nonneg t (α := ℝ)
    refine ⟨?_,?_,?_,rank⟩ <;> simp only [show (2:ℕ) ≠ 3 by decide,ite_false,Nat.reduceSub,pow_one,h.1,h.2]
    · nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg e) (by linarith : 0 ≤ (e:ℝ)-1))
        (sub_nonneg.mpr lo'),mul_le_mul_of_nonneg_right hi' t0,t0]
    · nlinarith only [sq_nonneg (e:ℝ),mul_le_mul_of_nonneg_right hi' t0,tp]
    · have prod := mul_le_mul (show (t:ℝ)-e+1 ≤ t by linarith) (show (t:ℝ)-e+2 ≤ t by linarith)
        (show 0 ≤ (t:ℝ)-e+2 by linarith) t0
      nlinarith only [prod,sq_nonneg (t:ℝ)]

end DimensionGrowth
