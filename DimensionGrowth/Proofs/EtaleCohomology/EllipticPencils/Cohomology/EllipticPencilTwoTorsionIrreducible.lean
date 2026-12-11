/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticInfinity
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticHalvingCover
public import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-! Irreducibility of the nonidentity two-torsion cubic after polynomial
base change of degree prime to three. This includes the Artin–Schreier
parameter of the product cover. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.FixedSquareEllipticInfinity
variable {k : Type} [Field k]

/-- The two competing pole orders force three times the degree of any
rational root to equal four times the degree of the base change. -/
theorem cubic_pole_order {A J y : RatFunc k} {n : ℕ} (pos : 0 < n)
    (small : A.intDegree ≤ 2 * n) (large : J.intDegree = 4 * n) (root : y^3 = A*y + J) :
    3 * y.intDegree = 4 * n := by
  have jnz : J ≠ 0 := by intro h; rw [h,RatFunc.intDegree_zero] at large; omega
  have ynz : y ≠ 0 := by intro h; simp [h] at root; exact jnz root.symm
  have cube : (y^3).intDegree = 3 * y.intDegree := by
    rw [pow_succ, pow_two,RatFunc.intDegree_mul (mul_ne_zero ynz ynz) ynz,RatFunc.intDegree_mul ynz ynz]; omega
  have upper : (A*y).intDegree ≤ max 0 (2 * (n:ℤ) + y.intDegree) := by
    by_cases ha : A = 0
    · simp [ha]
    · rw [RatFunc.intDegree_mul ha ynz]; omega
  have down := RatFunc.intDegree_add_le (show A*y+J ≠ 0 from root ▸ pow_ne_zero 3 ynz)
  have expr : y^3 + -(A*y) = J := by rw [root]; abel
  have up := RatFunc.intDegree_add_le (show y^3 + -(A*y) ≠ 0 from expr ▸ jnz)
  rw [← root,cube,large] at down
  rw [expr,large,cube,RatFunc.intDegree_neg] at up
  omega

variable (m d e : k)

private def pencilA : k[X] := 3 * quarticI (4*(C m+X)-2*C e) (C e^2-2*C d-10*C m-6*X)
    (4*C m+2*C e*(C d+C m+X)) ((C d+C m+X)^2)
private def pencilJ : k[X] := quarticJ (4*(C m+X)-2*C e) (C e^2-2*C d-10*C m-6*X)
    (4*C m+2*C e*(C d+C m+X)) ((C d+C m+X)^2)

private theorem pencilA_degree : (pencilA m d e).natDegree ≤ 2 := by
  unfold pencilA quarticI
  compute_degree

private theorem pencilJ_degree [NeZero (2:k)] [NeZero (3:k)] : (pencilJ m d e).natDegree = 4 := by
  have le : (pencilJ m d e).natDegree ≤ 4 := by unfold pencilJ quarticJ; compute_degree
  have lc : (pencilJ m d e).coeff 4 = -(432:k) := by unfold pencilJ quarticJ; compute_degree!
  apply natDegree_eq_of_le_of_coeff_ne_zero le
  rw [lc,neg_ne_zero,show (432:k) = 2^4*3^3 by norm_num1]
  exact mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (pow_ne_zero _ (NeZero.ne _))

/-- Over the function field after any polynomial substitution of degree
prime to three, the actual cubic defining the finite étale two-torsion
cover stays irreducible, in every characteristic other than two and three. -/
theorem twoTorsionCubic_irreducible [NeZero (2:k)] [NeZero (3:k)] (T : k[X]) (cop : ¬ 3 ∣ T.natDegree) :
    let W := (fixedSquareDoubleCover (RatFunc.C m) (RatFunc.C d) (RatFunc.C e) (algebraMap k[X] (RatFunc k) T)).curve
    Irreducible (EllipticHalving.cubic W.a₂ W.a₄ W.a₆) := by
  intro W
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [(EllipticHalving.cubic_degree ..).2]; decide
  intro x hx
  have h : x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ = 0 := by simpa [IsRoot,EllipticHalving.cubic] using hx
  let φ := algebraMap k[X] (RatFunc k)
  let t := φ T
  have constMap (b : k) : φ (C b) = RatFunc.C b := RatFunc.algebraMap_C b
  let f := (φ).comp (Polynomial.eval₂RingHom (Polynomial.C : k →+* k[X]) T)
  have fc (b : k) : f (C b) = RatFunc.C b := by simp [f,constMap]
  have fx : f X = t := by simp [f,t]
  have deg (p : k[X]) : (f p).intDegree = p.natDegree * T.natDegree := by
    change (φ (p.comp T)).intDegree = _
    rw [RatFunc.intDegree_polynomial,Polynomial.natDegree_comp,Nat.cast_mul]
  obtain ⟨hi,hj⟩ := quarticInvariants (RatFunc.C m) (RatFunc.C d) (RatFunc.C e) t
  have iEq : f (pencilA m d e) = 3*(W.a₂^2-3*W.a₄) := by
    rw [hi]; simp only [pencilA,quarticI,map_add,map_sub,map_pow,map_mul,map_ofNat,fc,fx]
  have jEq : f (pencilJ m d e) = -2*W.a₂^3+9*W.a₂*W.a₄-27*W.a₆ := by
    rw [hj]; simp only [pencilJ,quarticJ,map_add,map_sub,map_pow,map_mul,map_ofNat,fc,fx]
  have small : (f (pencilA m d e)).intDegree ≤ 2*T.natDegree := by
    rw [deg]; exact_mod_cast Nat.mul_le_mul_right T.natDegree (pencilA_degree m d e)
  have large : (f (pencilJ m d e)).intDegree = 4*T.natDegree := by rw [deg,pencilJ_degree]; norm_num
  have root : (3*x+W.a₂)^3 = f (pencilA m d e)*(3*x+W.a₂)+f (pencilJ m d e) := by
    rw [iEq,jEq]; linear_combination 27*h
  have forced := cubic_pole_order (by omega : 0 < T.natDegree) small large root
  omega

end DimensionGrowth.FixedSquareEllipticInfinity
