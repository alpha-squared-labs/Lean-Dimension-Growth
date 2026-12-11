/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.StepanovSquareCovers
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.WeierstrassSingularTrace
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree

/-! In odd characteristic the affine Weierstrass equation is a quadratic
cover of the line defined by a polynomial of degree three. -/

public noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical
namespace DimensionGrowth

/-- A one-sided estimate with an absolute constant, sufficient for the
determinant method, for every Weierstrass equation in odd characteristic. -/
theorem oddWeierstrass_pointCount {k : Type} [Field k] [Fintype k] (W : WeierstrassCurve k)
    (odd : ringChar k ≠ 2) (large : 100 ≤ Nat.card k) :
    ({p : Vec k 2 | W.toAffine.Equation (p 0) (p 1)}.ncard : ℝ) ≤
      residueSize k + 1210*Real.sqrt (residueSize k) := by
  have two : (2:k) ≠ 0 := fun z ↦ odd (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using z))
  have four : (4:k) ≠ 0 := by
    rw [show (4:k) = 2*2 by norm_num]
    exact mul_ne_zero two two
  let f := W.Ψ₂Sq
  have deg : f.natDegree=3 := W.natDegree_Ψ₂Sq four
  have nsq (b : k) (g : k[X]) : f ≠ C b*g^2 := by
    intro eq
    by_cases bz : b=0
    · simp [eq,bz] at deg
    · rw [eq,natDegree_C_mul bz,natDegree_pow] at deg
      omega
  have parity := FiniteField.odd_card_of_char_ne_two odd
  have div : 2 ∣ Nat.card k - 1 := by rw [Nat.card_eq_fintype_card]; omega
  let R := Finset.univ.filter (fun p : k × k ↦ p.2^2 = f.eval p.1)
  have double : R.card ≤ Nat.card k + 1210*(Nat.card k).sqrt := by
    simpa only [show 3+2*3+1+4*(2*3+4)^2*3=1210 by decide] using
      stepanovSquareCover_card f 3 deg div nsq large
  let changeY (z : Vec k 2) : k × k := (z 0, 2*z 1 + W.a₁*z 0 + W.a₃)
  have maps {z : Vec k 2} (h : W.toAffine.Equation (z 0) (z 1)) : changeY z ∈ R := by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (2*z 1 + W.a₁*z 0 + W.a₃)^2 = W.Ψ₂Sq.eval (z 0)
    simp only [WeierstrassCurve.Ψ₂Sq,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
      eval_add,eval_mul,eval_pow,eval_X,eval_C]
    linear_combination 4 * (W.toAffine.equation_iff _ _).mp h
  have inj : Function.Injective changeY := by
    intro z t eq
    have x : z 0=t 0 := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    change 2*z 1 + W.a₁*z 0 + W.a₃ = 2*t 1 + W.a₁*t 0 + W.a₃ at b
    rw [x] at b
    have y := mul_left_cancel₀ two (add_right_cancel (add_right_cancel b))
    ext i
    fin_cases i <;> assumption
  have comp := Set.ncard_le_ncard_of_injOn (s:={p : Vec k 2 | W.toAffine.Equation (p 0) (p 1)})
    (t:=(R:Set (k×k))) changeY (fun _ h ↦ maps h) inj.injOn
  rw [Set.ncard_coe_finset] at comp
  have est : ({p : Vec k 2 | W.toAffine.Equation (p 0) (p 1)}.ncard : ℝ) ≤
      (Nat.card k : ℝ) + 1210*((Nat.card k).sqrt : ℝ) := by exact_mod_cast comp.trans double
  rw [show residueSize k = (Nat.card k : ℝ) by simp [residueSize]]
  exact est.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt
    (by norm_num : (0:ℝ) ≤ 1210)))

/-- The remaining elliptic trace input is confined to finite fields of
characteristic two. The point type includes the origin at infinity. -/
def ellipticTraceBoundInCharTwo : Prop :=
  ∀ (k : Type) [Field k] [Fintype k], ringChar k = 2 → ∀ (W : WeierstrassCurve k) [W.IsElliptic],
    ((Nat.card k : ℤ) + 1 - Nat.card W.toAffine.Point)^2 ≤ 4*(Nat.card k : ℤ)

/-- All affine plane cubics are covered by the known singular estimates,
the odd-characteristic double-cover estimate, and Hasse in characteristic two. -/
theorem finiteField_planeCubic_of_characteristicTwo (hasse : ellipticTraceBoundInCharTwo) :
    finiteFieldSmoothProjectivePlaneCubicCount := by
  apply finiteField_planeCubic_of_weierstrassUpper 1210 100 (by norm_num)
  intro k _ _ large W
  by_cases char : ringChar k = 2
  · have trace := weierstrass_trace_of_ellipticModel W (fun [_] ↦ hasse k char W)
    exact (weierstrass_upper_of_trace W trace).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 1210) (Real.sqrt_nonneg _)))
  · apply oddWeierstrass_pointCount W char
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast large

end DimensionGrowth
