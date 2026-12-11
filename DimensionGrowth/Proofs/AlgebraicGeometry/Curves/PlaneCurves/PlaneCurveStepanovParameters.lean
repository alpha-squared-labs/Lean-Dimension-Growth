/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-! Degree and multiplicity choices for Stepanov interpolation on a plane curve.
The only geometric input is the stable Hilbert function of its degree filtration. -/

public section
namespace DimensionGrowth

private theorem stepanov_jet_cost {d q J M a : ℕ} (hd : 0 < d)
    (hM : M ≤ d*J) (hJ : J^2 ≤ q) (ha : q ≤ 4*a) (apos : 0 < a) :
    M*(d*(J+2*d*M)) < a*(16*d^4) := by
  have degree : d^2 ≤ d^4 := Nat.pow_le_pow_right hd (by decide)
  calc
    M*(d*(J+2*d*M)) ≤ (d*J)*(d*(J+2*d*(d*J))) := by gcongr
    _ = d^2*J^2 + 2*d^4*J^2 := by ring
    _ ≤ 3*d^4*J^2 := by nlinarith only [Nat.mul_le_mul_right (J^2) degree]
    _ ≤ 3*d^4*q := Nat.mul_le_mul_left _ hJ
    _ < a*(16*d^4) := by
      nlinarith only [Nat.mul_le_mul_left (3*d^4) ha, Nat.mul_pos (pow_pos hd 4) apos]

private theorem stepanov_bezout_budget {d q A J M L : ℕ} (small : d*A ≤ q)
    (scale : M+L = d*J) (square : q ≤ 4*J^2) (mult : J ≤ M) :
    d*(A+q*J) ≤ M*(q+4*(L+1)*J) := by
  calc
    d*(A+q*J) = d*A+q*(M+L) := by rw [scale]; ring
    _ ≤ M*q+(L+1)*q := by nlinarith only [small]
    _ ≤ M*q+(L+1)*(4*J^2) := Nat.add_le_add_left (Nat.mul_le_mul_left _ square) _
    _ ≤ M*(q+4*(L+1)*J) := by
      nlinarith only [Nat.mul_le_mul_right (4*(L+1)*J) mult]

/-- For fixed plane degree, choose the two coefficient degrees and a positive
jet order. There are strictly more unknowns than jet conditions, and Bézout
after division by the jet order has leading term exactly the field size.
The threshold and square-root error constant depend only on the degree. -/
theorem planeCurve_stepanovParameters (d : ℕ) (hd : 4 ≤ d) :
    ∃ (q₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ q ≥ q₀, ∀ H : ℕ → ℕ,
      (∀ t, d ≤ t → 2*H t+d^2 = d*(2*t+3)) →
      ∃ A J M : ℕ, d ≤ A ∧ d ≤ J ∧ 0 < M ∧ d*A < q ∧ M ≤ q ∧
        M*H (A+J+2*d*M) < H A*H J ∧
        ((d*(A+q*J) : ℕ) : ℝ) ≤ (M : ℝ)*((q : ℝ)+C*Real.sqrt q) := by
  let L := 32*d^4
  let S := L+2*d^2+2*d+4
  refine ⟨S^2, (4*(L+1) : ℕ), by positivity, ?_⟩
  intro q large H hilbert
  let J := q.sqrt
  let A := q/(2*d)
  let M := d*J-L
  have hdpos : 0 < d := by omega
  have denom : 0 < 2*d := by omega
  have lower : S ≤ J := Nat.le_sqrt'.mpr large
  have square : J^2 ≤ q := Nat.sqrt_le' q
  have Jq : J ≤ q := Nat.sqrt_le_self q
  have dJ : d ≤ J := by dsimp only [S] at lower; omega
  have Jpos : 0 < J := by omega
  have qroom : 2*d^2 ≤ q := by dsimp only [S] at lower; omega
  have dA : d ≤ A := (Nat.le_div_iff_mul_le denom).mpr (by nlinarith only [qroom])
  have aq := Nat.div_mul_le_self q (2*d)
  change A*(2*d) ≤ q at aq
  have aq' : q < (A+1)*(2*d) := (Nat.div_lt_iff_lt_mul denom).mp (Nat.lt_succ_self A)
  have small : d*A < q := by
    nlinarith only [aq,Nat.mul_pos hdpos (lt_of_lt_of_le hdpos dA)]
  have scaleRoom : J+L ≤ d*J := by
    have LJ : L ≤ J := by dsimp only [S] at lower; omega
    have := Nat.mul_le_mul_right J (show 2 ≤ d by omega)
    omega
  have scale : M+L = d*J := Nat.sub_add_cancel (by omega)
  have JM : J ≤ M := by omega
  have MdJ : M ≤ d*J := by omega
  have Mq : M ≤ q := MdJ.trans ((Nat.mul_le_mul_right J dJ).trans (by simpa [sq] using square))
  have aLarge : q ≤ 4*H A := by nlinarith only [hilbert A dA,aq',qroom]
  have apos : 0 < H A := by omega
  have growth : H (A+J+2*d*M) = H A + d*(J+2*d*M) := by
    nlinarith only [hilbert (A+J+2*d*M) (by omega),hilbert A dA]
  have reserve : M+16*d^4 ≤ H J := by
    have degree : d^2 ≤ d^4 := Nat.pow_le_pow_right hdpos (by decide)
    dsimp only [L] at scale
    nlinarith only [scale,hilbert J dJ,degree]
  have conditions : M*H (A+J+2*d*M) < H A*H J := by
    rw [growth,Nat.mul_add]
    calc
      _ < M*H A + H A*(16*d^4) :=
        Nat.add_lt_add_left (stepanov_jet_cost hdpos MdJ square aLarge apos) _
      _ = H A*(M+16*d^4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ reserve
  have upper : q ≤ 4*J^2 := by
    have near : J+1 ≤ 2*J := by omega
    exact (Nat.lt_succ_sqrt' q).le.trans ((Nat.pow_le_pow_left near 2).trans_eq (by ring))
  have error := stepanov_bezout_budget small.le scale upper JM
  have below : (J : ℝ) ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by exact_mod_cast square)
  refine ⟨A,J,M,dA,dJ,by omega,small,Mq,conditions,?_⟩
  calc
    _ ≤ (M : ℝ)*((q : ℝ)+(4*(L+1) : ℕ)*(J : ℝ)) := by exact_mod_cast error
    _ ≤ _ := by gcongr

end DimensionGrowth
