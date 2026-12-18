/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ParametricPlane
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d e r : ℕ}

theorem powerRoots [IsAlgClosed k] {f p : Polynomial k}
    (cap : f.natDegree ≤ 4) (nz : f ≠ 0)
    (van : ∀ z, f.eval z = 0 → p.eval z = 0) : f ∣ p^4 := by
  by_cases np : p = 0
  · simp [np]
  apply (IsAlgClosed.splits f).dvd_of_roots_le_roots nz
  rw [Polynomial.roots_pow,Multiset.le_iff_count]
  intro a
  by_cases zero : a ∈ f.roots
  · have hp := (Polynomial.mem_roots np).mpr (van a ((Polynomial.mem_roots nz).mp zero))
    have pos : 0 < p.roots.count a := Multiset.count_pos.mpr hp
    have le := (Multiset.count_le_card a f.roots).trans (Polynomial.card_roots' f)
    simp only [show 4 • p.roots = p.roots+p.roots+p.roots+p.roots by
      rw [show (4:ℕ) = 1+1+1+1 from rfl,add_smul,add_smul,add_smul,one_smul],Multiset.count_add]
    omega
  rw [Multiset.count_eq_zero.mpr zero]
  exact Nat.zero_le _

def dropTerm (f q : Polynomial k) (i : ℕ) :=
  Polynomial.C (f.coeff 4) * q - Polynomial.C (q.coeff (4+i)) * (Polynomial.X^i*f)

theorem dropBound {f q : Polynomial k} (hf : f.natDegree ≤ 4) {i : ℕ}
    (hq : q.natDegree ≤ 4+i) : (dropTerm f q i).natDegree ≤ 3+i := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [dropTerm,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  rcases (show j = 4+i ∨ 4+i < j by omega) with rfl|h
  · rw [Polynomial.coeff_X_pow_mul,mul_comm,sub_self]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),Polynomial.coeff_X_pow_mul',
    if_pos (by omega),Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < j-i by omega)]
  ring

theorem dropEval (f q : Polynomial k) (i : ℕ) (a : k) :
    (dropTerm f q i).eval a = f.coeff 4*q.eval a - q.coeff (4+i)*(a^i*f.eval a) := by
  simp [dropTerm]

def reduceFour (f q : Polynomial k) : ℕ → Polynomial k
  | 0 => q
  | j+1 => reduceFour f (dropTerm f q j) j

theorem reduceBound {f q : Polynomial k} (hf : f.natDegree ≤ 4)
    (hq : q.natDegree ≤ 3+m) : (reduceFour f q m).natDegree ≤ 3 := by
  induction m generalizing q with
  | zero => exact hq
  | succ m ih => exact ih (dropBound hf (by omega))

theorem reduceEval {f q : Polynomial k} (hf : f.eval 0 = 0) (nz : f.coeff 4 ≠ 0)
    (hq : q.eval 0 ≠ 0) : (reduceFour f q m).eval 0 ≠ 0 := by
  induction m generalizing q with
  | zero => exact hq
  | succ m ih =>
    apply ih (q:=dropTerm f q m)
    rw [dropEval,hf,mul_zero,mul_zero,sub_zero]
    exact mul_ne_zero nz hq

theorem reduceDvd {f q : Polynomial k} (h : f ∣ q) : f ∣ reduceFour f q m := by
  induction m generalizing q with
  | zero => exact h
  | succ m ih =>
    apply ih (q:=dropTerm f q m)
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right (dvd_mul_left ..) _)

end DimensionGrowth.SharpTest

