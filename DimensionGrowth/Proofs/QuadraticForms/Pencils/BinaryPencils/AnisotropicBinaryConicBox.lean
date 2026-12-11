/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.AffineBinaryConic

/-! A binary affine conic with anisotropic leading form, including its
singular levels. All constants are uniform in all six coefficients. -/
public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

theorem anisotropicBinaryConic_boxCount (K : Type) [Field K] [NumberField K] (η : ℝ) (hη : 0 < η) :
    ∃ C ≥ (1 : ℝ), ∀ (q : Vec K 6) (B : ℝ), 2 ≤ B →
      (∀ x y : K, q 0*x^2 + q 1*x*y + q 2*y^2 = 0 → x=0 ∧ y=0) →
      CardBound (zeroBox (affineBinaryPolynomial q) B) (C*B^η) := by
  obtain ⟨C,_,reg⟩ := regularBinaryConic_boxCount K η hη
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro q B big anis
  have na : q 0 ≠ 0 := fun hz ↦ one_ne_zero (anis 1 0 (by simp [hz])).1
  let Δ := affineBinaryDiscriminant q
  have ns : ¬ IsSquare Δ := by
    rintro ⟨s,hs⟩
    have h : q 1^2-4*q 0*q 2 = s*s := hs
    have vanish : q 0*(s-q 1)^2 + q 1*(s-q 1)*(2*q 0) + q 2*(2*q 0)^2 = 0 := by
      linear_combination -q 0*h
    exact (mul_ne_zero (by norm_num : (2:K) ≠ 0) na) (anis _ _ vanish).2
  have nd : Δ ≠ 0 := fun h ↦ ns (h ▸ IsSquare.zero)
  by_cases noncritical : affineBinaryCritical q ≠ 0
  · exact (reg q B big na nd noncritical).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have crit := not_not.mp noncritical
  have coords (p : Vec K 2) (root : eval p (affineBinaryPolynomial q)=0) :
      Δ*p 1-(2*q 0*q 4-q 1*q 3)=0 ∧ 2*q 0*p 0+q 1*p 1+q 3=0 := by
    rw [affineBinaryPolynomial_eval] at root
    let u := Δ*p 1-(2*q 0*q 4-q 1*q 3)
    let v := 2*q 0*p 0+q 1*p 1+q 3
    have eq : u^2 = Δ*v^2 := sub_eq_zero.mp (by
      simpa only [crit,root,mul_zero,sub_zero] using affineBinary_normIdentity q (p 0) (p 1))
    have zero : v=0 := by
      by_contra nv
      apply ns
      refine ⟨u/v,?_⟩
      field_simp
      linear_combination -eq
    have nil : u=0 := (pow_eq_zero_iff (by decide : 2≠0)).mp (by simpa [zero] using eq)
    exact ⟨nil,zero⟩
  have one : (zeroBox (affineBinaryPolynomial q) B).Subsingleton := by
    intro x hx y hy
    have X := coords x hx.2
    have Y := coords y hy.2
    have last : x 1=y 1 := mul_left_cancel₀ nd (by linear_combination X.1-Y.1)
    have first : x 0=y 0 := mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) na) (by
      rw [last] at X; linear_combination X.2-Y.2)
    funext i
    fin_cases i <;> assumption
  exact ⟨one.finite,(Nat.cast_le_one.mpr ((Set.ncard_le_one_iff one.finite).mpr (fun ha hb ↦ one ha hb))).trans
    (one_le_mul_of_one_le_of_one_le (le_max_left ..) (Real.one_le_rpow (by linarith) hη.le))⟩

end DimensionGrowth
