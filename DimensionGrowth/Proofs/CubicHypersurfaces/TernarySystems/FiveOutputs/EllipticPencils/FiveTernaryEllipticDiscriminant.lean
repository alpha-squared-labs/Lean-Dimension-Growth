/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticInfinity
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.MixedKloostermanCurveTrace
import Mathlib.Tactic.ComputeDegree

/-! The elliptic open in the pencil is cut out by a single nonzero degree
eight discriminant, even at exceptional choices of the original frequencies. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical
namespace DimensionGrowth
open FixedSquareEllipticInfinity
variable {k : Type} [Field k]

def fixedSquareDiscriminant (m d e : k) : k[X] :=
  (fixedSquareDoubleCover (C m) (C d) (C e) X).curve.Δ

theorem fixedSquareDiscriminant_eval (m d e t : k) :
    (fixedSquareDiscriminant m d e).eval t = (fixedSquareDoubleCover m d e t).curve.Δ := by
  have h := congrArg WeierstrassCurve.Δ (fixedSquareCurve_map (evalRingHom t) (C m) (C d) (C e) X)
  simpa only [fixedSquareDiscriminant,map_Δ,coe_evalRingHom,eval_C,eval_X] using h

theorem fixedSquareDiscriminant_degree [NeZero (2:k)] [NeZero (3:k)] (m d e : k) :
    (fixedSquareDiscriminant m d e).natDegree = 8 := by
  let W := (fixedSquareDoubleCover (C m) (C d) (C e) X).curve
  let a : k[X] := 4*(C m+X)-2*C e
  let b : k[X] := C e^2-2*C d-10*C m-6*X
  let c : k[X] := 4*C m + 2*C e*(C d+C m+X)
  let h : k[X] := (C d+C m+X)^2
  let I := quarticI a b c h
  let J := quarticJ a b c h
  obtain ⟨i,j⟩ := quarticInvariants (C m) (C d) (C e) X
  change W.a₂^2-3*W.a₄=I at i
  change -2*W.a₂^3+9*W.a₂*W.a₄-27*W.a₆=J at j
  have eq : C (27:k) * fixedSquareDiscriminant m d e = C (16:k) * (4*I^3-J^2) := by
    rw [←i,←j]
    change C (27:k)*W.Δ = _
    simp only [WeierstrassCurve.Δ,b₂,b₄,b₆,b₈,show W.a₁=0 from rfl,show W.a₃=0 from rfl,map_ofNat]
    ring
  have di : I.natDegree ≤ 2 := by dsimp [I,quarticI,a,b,c,h]; compute_degree
  have boundJ : J.natDegree ≤ 4 := by dsimp [J,quarticJ,a,b,c,h]; compute_degree
  have lead : J.coeff 4 = -(432:k) := by simp only [J,quarticJ,a,b,c,h]; compute_degree!
  have dj : J.natDegree = 4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero boundJ
    rw [lead,neg_ne_zero, show (432:k) = 2^4*3^3 by norm_num1]
    exact mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (pow_ne_zero _ (NeZero.ne _))
  have d₂ : (J^2).natDegree = 8 := by rw [natDegree_pow,dj]
  have d₁ : (4*I^3).natDegree ≤ 6 := by compute_degree; omega
  have right := natDegree_sub_eq_right_of_natDegree_lt (lt_of_le_of_lt d₁ (d₂ ▸ (by decide : 6<8)))
  have leftNonzero : (27:k) ≠ 0 := (show (27:k)=3^3 by norm_num1) ▸ pow_ne_zero _ (NeZero.ne _)
  have rightNonzero : (16:k) ≠ 0 := (show (16:k)=2^4 by norm_num1) ▸ pow_ne_zero _ (NeZero.ne _)
  have degree := congrArg natDegree eq
  rwa [natDegree_C_mul leftNonzero,natDegree_C_mul rightNonzero,right,d₂] at degree

/-- The complement of the elliptic open consists of the distinct
geometric discriminant roots and the one point at infinity. -/
theorem fixedSquareEllipticPunctures_card [NeZero (2:k)] [NeZero (3:k)] (m d e : k) :
    (kloostermanPunctures (fixedSquareDiscriminant m d e)).card ≤ 9 := by
  simpa only [fixedSquareDiscriminant_degree] using kloostermanPunctures_card (fixedSquareDiscriminant m d e)

theorem fixedSquareDiscriminant_open (m d e t : k) :
    (fixedSquareDoubleCover m d e t).curve.IsElliptic ↔ (fixedSquareDiscriminant m d e).eval t ≠ 0 := by
  rw [isElliptic_iff,isUnit_iff_ne_zero,fixedSquareDiscriminant_eval]

end DimensionGrowth
