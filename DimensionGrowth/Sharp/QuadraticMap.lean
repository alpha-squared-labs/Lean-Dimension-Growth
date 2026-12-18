/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CentreMaps
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}

theorem agreeOff (nz : G ≠ 0) (e : ∀ z, eval z G ≠ 0 → eval z F = eval z P) :
    F = P := by
  apply mul_left_cancel₀ nz
  apply MvPolynomial.funext
  intro z
  rw [map_mul,map_mul]
  by_cases h : eval z G = 0
  · rw [h,zero_mul,zero_mul]
  rw [e z h]

namespace Centre

variable (c : Centre F x a)
include c

theorem forwardEq :
    pull (transPolys F x a 1) (imageFive F x a) = (ell F x)^6 * F := by
  apply agreeOff (G:=ell F x) (linNz c.sm)
  intro z nz
  rw [evEll] at nz
  rw [evPull,transEval,map_mul,map_pow,evEll]
  have b := c.backward (transPoint F x a 1 z)
  rw [c.inverse,c.hom.eval_smul,c.lineTrans] at b
  apply mul_left_cancel₀ (pow_ne_zero 6 nz)
  linear_combination -b

theorem forward (y : Vec k n) :
    eval (transPoint F x a 1 y) (imageFive F x a) = J F x y ^ 6 * eval y F := by
  have e := congrArg (eval y) c.forwardEq
  rwa [evPull,transEval,map_mul,map_pow,evEll] at e

theorem shiftFive (y : Vec k n) (t : k) :
    let l := J F x y
    let p := eval y (bend F x a)
    eval (y+t • x) (imageFive F x a) = eval y (imageFive F x a) +
      t * (l * J F y x - 2*p*eval y (second F x) + 3*p^2) +
      t^2 * (3*(a ⬝ᵥ y)*l^2 - 2*l*p) + t^3*l^2 := by
  dsimp only
  rw [fiveEval,c.lineShift,c.bendShift,c.expansion,c.firstShift,
    dotProduct_add,dotProduct_smul,c.scale,fiveEval,bendEval,smul_eq_mul]
  ring

end Centre

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticQuadraticMap : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n} {x a : Vec k n},
    Centre F x a → (imageFive F x a).IsHomogeneous 5 ∧
    ∀ z : Vec k n, (∀ s : k, transPoint F x a (-s) (transPoint F x a s z) = J F x z ^ 3 • z) ∧
      eval (transPoint F x a (-1) z) F = J F x z ^ 3 * eval z (imageFive F x a) ∧
      eval (transPoint F x a 1 z) (imageFive F x a) = J F x z ^ 6 * eval z F

theorem Result.quarticQuadraticMap : Claim.quarticQuadraticMap := by
  intro k _ _ n F x a c
  exact ⟨fiveHom c.hom x a,fun z ↦ ⟨c.inverse z,c.backward z,c.forward z⟩⟩

end DimensionGrowth
