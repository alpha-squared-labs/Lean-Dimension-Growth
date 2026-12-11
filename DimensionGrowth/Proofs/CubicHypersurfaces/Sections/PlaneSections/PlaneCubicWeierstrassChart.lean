/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Sources
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic

/-! The plane cubic in the chart opposite the tangent at a rational
smooth point. The change to Weierstrass form works in every characteristic,
including when the point is not a flex. -/

@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth

/-- After the tangent is sent to infinity, the cubic from a smooth
point has this monic quadratic equation in y. -/
structure PlaneCubicTangentChart (k : Type) where
  A : k
  B : k
  C : k
  D : k
  E : k
  F : k
  G : k

namespace PlaneCubicTangentChart
variable {k : Type} [Field k] (H : PlaneCubicTangentChart k)

def onCurve (z : Vec k 2) : Prop :=
  let x := z 0
  let y := z 1
  y^2 + (H.A*x^2 + H.B*x + H.C)*y = H.D*x^3 + H.E*x^2 + H.F*x + H.G

/-- An injective map to actual affine Weierstrass solutions outside the
single line y+s x+t=0. Its inverse on the nonflex open recovers x from
V/U, so no separability or rational flex condition is involved. -/
theorem weierstrassOpen (cubic : H.A ≠ 0 ∨ H.D ≠ 0) :
    ∃ (W : WeierstrassCurve k) (s t : k) (f : Vec k 2 → Vec k 2),
      let O := {z : Vec k 2 | H.onCurve z ∧ z 1+s*z 0+t ≠ 0}
      Set.MapsTo f O {p | W.toAffine.Equation (p 0) (p 1)} ∧ Set.InjOn f O := by
  by_cases az : H.A = 0
  · have nd := cubic.resolve_left (not_not.mpr az)
    let W : WeierstrassCurve k := ⟨H.B,H.E,H.D*H.C,H.D*H.F,H.D^2*H.G⟩
    let f (z : Vec k 2) := H.D • z
    refine ⟨W,0,0,f,?_,(smul_right_injective _ nd).injOn⟩
    intro z hz
    apply (W.toAffine.equation_iff ..).mpr
    have rel := hz.1
    dsimp only [onCurve] at rel
    change (H.D*z 1)^2+H.B*(H.D*z 0)*(H.D*z 1)+(H.D*H.C)*(H.D*z 1) =
      (H.D*z 0)^3+H.E*(H.D*z 0)^2+(H.D*H.F)*(H.D*z 0)+H.D^2*H.G
    rw [az] at rel
    linear_combination H.D^2*rel
  let d := H.D/H.A
  let r := (d^2+H.B*d-H.E)/H.A
  let b := 2*d+H.B
  let c := H.C-2*r
  let l := H.C*d-H.F-b*r
  let h := r^2-H.C*r-H.G
  have dd : H.A*d = H.D := mul_div_cancel₀ _ az
  have rr : H.A*r = d^2+H.B*d-H.E := mul_div_cancel₀ _ az
  let U (z : Vec k 2) := z 1-d*z 0+r
  let W : WeierstrassCurve k := ⟨-b,-H.A*c,H.A*l,H.A^2*h,0⟩
  let f (z : Vec k 2) : Vec k 2 := ![-H.A*U z,H.A^2*(z 0*U z)]
  refine ⟨W,-d,r,f,?_,?_⟩
  · intro z hz
    have rel := hz.1
    dsimp only [onCurve] at rel
    have quad : H.A*(z 0)^2*U z+b*z 0*U z+l*z 0+(U z)^2+c*U z+h = 0 := by
      dsimp only [b,c,l,h,U]
      linear_combination rel - (z 0)^3*dd + (z 0)^2*rr
    apply (W.toAffine.equation_iff ..).mpr
    change (H.A^2*(z 0*U z))^2 + (-b)*(-H.A*U z)*(H.A^2*(z 0*U z)) +
      (H.A*l)*(H.A^2*(z 0*U z)) =
      (-H.A*U z)^3+(-H.A*c)*(-H.A*U z)^2+(H.A^2*h)*(-H.A*U z)+0
    linear_combination H.A^3 * U z * quad
  · intro z hz z' _ same
    have first : -H.A*U z = -H.A*U z' := congrFun same 0
    have second : H.A^2*(z 0*U z) = H.A^2*(z' 0*U z') := congrFun same 1
    have eqU := mul_left_cancel₀ (neg_ne_zero.mpr az) first
    rw [←eqU] at second
    have nz : U z ≠ 0 := by simpa only [U,sub_eq_add_neg,neg_mul] using hz.2
    have eqX := mul_right_cancel₀ nz (mul_left_cancel₀ (pow_ne_zero _ az) second)
    have eqY : z 1=z' 1 := by
      dsimp only [U] at eqU
      rw [eqX] at eqU
      linear_combination eqU
    exact funext fun i ↦ by fin_cases i <;> assumption

end PlaneCubicTangentChart
end DimensionGrowth
