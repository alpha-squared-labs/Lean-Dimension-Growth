/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LinePrimitive
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}

structure Centre (F : Poly k n) (x a : Vec k n) : Prop where
  hom : F.IsHomogeneous 4
  on : eval x F = 0
  sm : gradientAt F x ≠ 0
  scale : a ⬝ᵥ x = 1

def second (F : Poly k n) (x : Vec k n) := C ((2:k)⁻¹) * polar (polar F x) x

theorem secondHom (hom : F.IsHomogeneous 4) (x : Vec k n) :
    (second F x).IsHomogeneous 2 := (homPolar (homPolar hom x) x).C_mul _

theorem secondVal (F : Poly k n) (x z : Vec k n) :
    2 * eval z (second F x) = J (polar F x) z x := by
  rw [second,map_mul,eval_C,←mul_assoc,mul_inv_cancel₀ (by norm_num),one_mul]; rfl

namespace Centre

variable (c : Centre F x a)
include c

theorem self : J F x x = 0 := by rw [eulerJ c.hom,c.on,mul_zero]

theorem mixed (y : Vec k n) : J (polar F x) x y = 3 * J F x y := by
  rw [Jswap,eulerJ (homPolar c.hom y)]
  norm_num [J]

theorem mixedTwo (y : Vec k n) : J (polar (polar F x) x) y x = 6 * J F x y := by
  rw [quadSym (homPolar (homPolar c.hom x) x),Jswap,eulerJ (homPolar (homPolar c.hom x) y)]
  change _ * J (polar F x) x y = _
  rw [c.mixed]
  norm_num
  ring

theorem secondShift (y : Vec k n) (t : k) :
    eval (y+t • x) (second F x) = eval y (second F x) + 3*t*J F x y := by
  have s : eval x (polar (polar F x) x) = 0 := by
    change J (polar F x) x x = 0
    rw [c.mixed,c.self,mul_zero]
  apply mul_left_cancel₀ (show (2:k) ≠ 0 by norm_num)
  rw [secondVal]
  change eval _ (polar (polar F x) x) = _
  rw [quadLine (homPolar (homPolar c.hom x) x),c.mixedTwo,s]
  have eq := secondVal F x y
  unfold J at eq
  linear_combination -eq

theorem firstShift (y : Vec k n) (t : k) :
    J F (y+t • x) x = J F y x + 2*t*eval y (second F x) + 3*t^2*J F x y := by
  let p := Polynomial.C (J F y x) + Polynomial.X * Polynomial.C (2*eval y (second F x)) +
    Polynomial.X^2 * Polynomial.C (3*J F x y)
  have der (s : k) : p.derivative.eval s = J (polar F x) (y+s • x) x := by
    rw [←secondVal,c.secondShift]
    simp [p,Polynomial.derivative_mul,Polynomial.derivative_pow]
    ring
  change eval _ (polar F x) = _
  rw [primitiveAlong p (by simp [p,J]) der]
  simp [p];ring

theorem expansion (y : Vec k n) (t : k) :
    eval (y+t • x) F = eval y F + t*J F y x + t^2*eval y (second F x) + t^3*J F x y := by
  let p := Polynomial.C (eval y F) + Polynomial.X * Polynomial.C (J F y x) +
    Polynomial.X^2 * Polynomial.C (eval y (second F x)) + Polynomial.X^3 * Polynomial.C (J F x y)
  have der (s : k) : p.derivative.eval s = J F (y+s • x) x := by
    rw [c.firstShift]
    simp [p,Polynomial.derivative_mul,Polynomial.derivative_pow]
    ring
  rw [primitiveAlong p (by simp [p]) der]
  simp [p];ring

end Centre

end DimensionGrowth.SharpTest

