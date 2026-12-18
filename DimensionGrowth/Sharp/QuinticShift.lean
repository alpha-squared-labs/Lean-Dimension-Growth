/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuinticPrime
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}

theorem cubicCompare {a b c u v w : k}
    (same : ∀ t : k, t*a + t^2*b + t^3*c = t*u + t^2*v + t^3*w) :
    b = v ∧ c = w := by
  constructor
  · linear_combination (same 1 + same (-1))/2
  · linear_combination (same 2 - 3 * same 1 - same (-1))/6

theorem Jfixed (h : ∀ t : k, eval (y+t • v) F = eval y F) : J F y v = 0 := by
  obtain ⟨p,ev,der⟩ := affineLine_polar_evaluation F y v
  have eq : p = Polynomial.C (eval y F) := Polynomial.funext fun t ↦ by rw [ev,h,Polynomial.eval_C]
  simpa [J,eq] using (der 0).symm

namespace Centre

variable (c : Centre F x a)
include c

theorem compareShift (tip : polar (imageFive F x a) v = 0) (z : Vec k n) (r : k) :
    let w := z+r • v
    (3*(a ⬝ᵥ w)*J F x w^2 - 2*J F x w*eval w (bend F x a) =
      3*(a ⬝ᵥ z)*J F x z^2 - 2*J F x z*eval z (bend F x a)) ∧
      J F x w^2 = J F x z^2 := by
  let A (y : Vec k n) := J F x y * J F y x - 2*eval y (bend F x a)*eval y (second F x) +
    3*eval y (bend F x a)^2
  apply cubicCompare (a:=A (z+r • v)) (u:=A z)
  intro t
  have h := c.shiftFive (z+r • v) t
  have e := c.shiftFive z t
  dsimp only at h e
  rw [add_right_comm z,fixedAlong tip,fixedAlong tip] at h
  dsimp only [A]
  linear_combination e - h

theorem lineVertex (tip : polar (imageFive F x a) v = 0) : J F x v = 0 := by
  have z := (c.compareShift tip 0 1).2
  simpa [Jdot] using z

theorem shiftVertex (tip : polar (imageFive F x a) v = 0) (z : Vec k n)
    (ne : J F x z ≠ 0) (r : k) :
    J F x (z+r • v) = J F x z ∧
    2*(eval (z+r • v) (bend F x a) - eval z (bend F x a)) = 3*r*(a ⬝ᵥ v)*J F x z := by
  have line : J F x (z+r • v) = J F x z := by
    rw [Jdot,dotProduct_add,dotProduct_smul,←Jdot,←Jdot,c.lineVertex tip];simp
  refine ⟨line,?_⟩
  have e := (c.compareShift tip z r).1
  rw [line,dotProduct_add,dotProduct_smul,smul_eq_mul] at e
  apply mul_left_cancel₀ ne
  linear_combination -e

def down (x a v : Vec k n) := (2:k) • v - (3*(a ⬝ᵥ v)) • x

theorem backVertex (tip : polar (imageFive F x a) v = 0) (z : Vec k n)
    (ne : J F x z ≠ 0) : J F (transPoint F x a (-1) z) (down x a v) = 0 := by
  apply Jfixed
  intro t
  let r := 2*t / J F x z
  obtain ⟨line,sh⟩ := c.shiftVertex tip z ne r
  have e : 2*t = r*J F x z := (div_mul_cancel₀ _ ne).symm
  have h : transPoint F x a (-1) z + t • down x a v = transPoint F x a (-1) (z+r • v) := by
    rw [transPoint,transPoint,line,down]
    ext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (v i - 3*(a ⬝ᵥ v)*x i/2)*e + x i*sh/2
  rw [h,c.backward,c.backward,line,fixedAlong tip]

end Centre

end DimensionGrowth.SharpTest

