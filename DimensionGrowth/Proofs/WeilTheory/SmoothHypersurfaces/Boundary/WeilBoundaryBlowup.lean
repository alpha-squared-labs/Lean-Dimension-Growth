/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryCharts

/-! The projective Artin–Schreier equation and the coordinate blowups at
infinity in the compactification used for Deligne, Weil I (8.10). -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.WeilDeformation

/-- In the chart `w = 1/y`, clearing the denominator of the original
phase equation gives the two monomials `w^q` and `z^d`. -/
theorem reciprocalCoverEquation {K : Type} [Field K] {n d : ℕ} (F : Poly K n)
    (degree : F.totalDegree ≤ d) (q : ℕ) (z w : K) (nz : z ≠ 0) (nw : w ≠ 0)
    (x : Vec K n) :
    (w⁻¹)^(q+1)-w⁻¹ = eval (z⁻¹ • x) F ↔
      eval (Fin.cons z x) (homogenized F d) * w^(q+1) = z^d * (1-w^q) := by
  rw [boundaryPhaseFraction F degree z nz x,eq_div_iff (pow_ne_zero _ nz)]
  have cancel : ((w⁻¹)^(q+1)-w⁻¹)*w^(q+1) = 1-w^q := by
    rw [sub_mul,← mul_pow,inv_mul_cancel₀ nw,one_pow,pow_succ',← mul_assoc,inv_mul_cancel₀ nw,one_mul]
  constructor
  · intro h
    rw [← h,mul_right_comm,cancel,mul_comm]
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero (q+1) nw)
    rw [h,mul_right_comm,cancel,mul_comm]

variable (R : Type*) [CommRing R]

/-- The two standard monomial substitutions in the blowup of a coordinate
intersection. The pullbacks of the two local divisor equations are
`(x,xy)` and `(xy,y)`, respectively. -/
def boundaryBlowupFirst : Poly R 2 →ₐ[R] Poly R 2 := aeval ![X 0, X 0*X 1]
def boundaryBlowupSecond : Poly R 2 →ₐ[R] Poly R 2 := aeval ![X 0*X 1, X 1]

/-- A finite subdivision by coordinate blowups. At each leaf the ratio of
the two functions, or its inverse, is a monomial with exponent gcd `g`. -/
inductive PrincipalAfterBoundaryBlowups (g : ℕ) : Poly R 2 → Poly R 2 → Prop where
  | first (c : Poly R 2) (a b : ℕ) (primitive : a.gcd b = g) :
      PrincipalAfterBoundaryBlowups g c (c*(X 0)^a*(X 1)^b)
  | second (c : Poly R 2) (a b : ℕ) (primitive : a.gcd b = g) :
      PrincipalAfterBoundaryBlowups g (c*(X 0)^a*(X 1)^b) c
  | blowup {f h} (left : PrincipalAfterBoundaryBlowups g (boundaryBlowupFirst R f) (boundaryBlowupFirst R h))
      (right : PrincipalAfterBoundaryBlowups g (boundaryBlowupSecond R f) (boundaryBlowupSecond R h)) :
      PrincipalAfterBoundaryBlowups g f h

variable {R}
private theorem principalAfter_mul {f h : Poly R 2} {g : ℕ} (sub : PrincipalAfterBoundaryBlowups R g f h)
    (c : Poly R 2) : PrincipalAfterBoundaryBlowups R g (c*f) (c*h) := by
  induction sub generalizing c with
  | first u a b eq => simpa only [mul_assoc] using PrincipalAfterBoundaryBlowups.first (R := R) (c*u) a b eq
  | second u a b eq => simpa only [mul_assoc] using PrincipalAfterBoundaryBlowups.second (R := R) (c*u) a b eq
  | blowup _ _ hl hr =>
    apply PrincipalAfterBoundaryBlowups.blowup
    · simpa only [map_mul] using hl (boundaryBlowupFirst R c)
    · simpa only [map_mul] using hr (boundaryBlowupSecond R c)

/-- The Euclidean algorithm principalizes `(z^d,w^q)` by the two
specified coordinate blowups. The exponents in every residual monomial
are relatively prime when `d` and `q` are relatively prime. -/
theorem principalizeBoundaryPowers (d q : ℕ) : PrincipalAfterBoundaryBlowups R (d.gcd q)
    ((X 0 : Poly R 2)^d) ((X 1 : Poly R 2)^q) := by
  by_cases hd : d = 0
  · subst d; simpa using PrincipalAfterBoundaryBlowups.first (R := R) 1 0 q rfl
  by_cases hq : q = 0
  · subst q; simpa using PrincipalAfterBoundaryBlowups.second (R := R) 1 d 0 rfl
  apply PrincipalAfterBoundaryBlowups.blowup
  · simp only [boundaryBlowupFirst,map_pow,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow]
    by_cases le : d ≤ q
    · have leaf := PrincipalAfterBoundaryBlowups.first (R := R) ((X 0)^d) (q-d) q (Nat.gcd_self_sub_left le)
      rwa [← pow_add,Nat.add_sub_of_le le] at leaf
    · have le' : q ≤ d := by omega
      have sub := principalAfter_mul (principalizeBoundaryPowers (d-q) q) ((X 0)^q)
      rwa [Nat.gcd_sub_self_left le',← pow_add,Nat.add_sub_of_le le'] at sub
  · simp only [boundaryBlowupSecond,map_pow,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow]
    by_cases le : q ≤ d
    · have leaf := PrincipalAfterBoundaryBlowups.second (R := R) ((X 1)^q) d (d-q) (Nat.gcd_self_sub_right le)
      rwa [mul_comm ((X 1)^q),mul_assoc,← pow_add,Nat.add_sub_of_le le] at leaf
    · have le' : d ≤ q := by omega
      have sub := principalAfter_mul (principalizeBoundaryPowers d (q-d)) ((X 1)^d)
      rwa [Nat.gcd_sub_self_right le',← pow_add,Nat.add_sub_of_le le',mul_comm ((X 1)^d)] at sub
termination_by d+q
decreasing_by all_goals omega

end DimensionGrowth.WeilDeformation
