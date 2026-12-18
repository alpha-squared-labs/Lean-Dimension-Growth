/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FourthExpansion
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable {a : Vec k n}

def ell (F : Poly k n) (x : Vec k n) := linForm (gradientAt F x)

def bend (F : Poly k n) (x a : Vec k n) :=
  second F x - C 3 * (linForm a * ell F x)

def imageFive (F : Poly k n) (x a : Vec k n) :=
  ell F x * F - bend F x a * polar F x + C 3 * (linForm a * (bend F x a)^2)

def transPoint (F : Poly k n) (x a : Vec k n) (s : k) (z : Vec k n) :=
  J F x z • z + (s * eval z (bend F x a)) • x

def transPolys (F : Poly k n) (x a : Vec k n) (s : k) (i : Fin n) :=
  ell F x * X i + C (s * x i) * bend F x a

theorem transEval (F : Poly k n) (x a : Vec k n) (s : k) (z : Vec k n) :
    (fun i ↦ eval z (transPolys F x a s i)) = transPoint F x a s z := by
  ext i
  simp [transPoint,transPolys,ell,evLin,Jdot]
  ring

theorem linHom (a : Vec k n) : (linForm a).IsHomogeneous 1 :=
  (homogeneousSubmodule (Fin n) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _

theorem evEll (F : Poly k n) (x z : Vec k n) : eval z (ell F x) = J F x z :=
  (evLin ..).trans (Jdot ..).symm

theorem bendEval (F : Poly k n) (x a z : Vec k n) :
    eval z (bend F x a) = eval z (second F x) - 3 * (a ⬝ᵥ z * J F x z) := by
  rw [bend,map_sub,map_mul,eval_C,map_mul,evLin,evEll]

theorem fiveEval (F : Poly k n) (x a z : Vec k n) :
    eval z (imageFive F x a) = J F x z * eval z F - eval z (bend F x a) * J F z x +
      3 * (a ⬝ᵥ z * eval z (bend F x a)^2) := by
  simp only [imageFive,map_add,map_sub,map_mul,eval_C,map_pow,evLin,evEll];rfl

theorem bendHom [CharZero k] (hom : F.IsHomogeneous 4) (x a : Vec k n) :
    (bend F x a).IsHomogeneous 2 :=
  (secondHom hom x).sub (((linHom a).mul (linHom _)).C_mul _)

theorem fiveHom [CharZero k] (hom : F.IsHomogeneous 4) (x a : Vec k n) :
    (imageFive F x a).IsHomogeneous 5 := by
  have b := bendHom hom x a
  exact (((linHom _).mul hom).sub (b.mul (homPolar hom x))).add (((linHom a).mul (b.pow 2)).C_mul _)

namespace Centre

variable [CharZero k] (c : Centre F x a)
include c

theorem lineShift (y : Vec k n) (t : k) : J F x (y+t • x) = J F x y := by
  rw [Jdot,dotProduct_add,dotProduct_smul,←Jdot,←Jdot,c.self];simp

theorem bendShift (y : Vec k n) (t : k) :
    eval (y+t • x) (bend F x a) = eval y (bend F x a) := by
  rw [bendEval,c.secondShift,c.lineShift,dotProduct_add,dotProduct_smul,c.scale,bendEval]
  simp [smul_eq_mul];ring

theorem lineTrans (y : Vec k n) (s : k) :
    J F x (transPoint F x a s y) = J F x y ^ 2 := by
  rw [transPoint,c.lineShift,Jdot,dotProduct_smul]
  simp [sq,Jdot]

theorem inverse (y : Vec k n) (s : k) :
    transPoint F x a (-s) (transPoint F x a s y) = (J F x y)^3 • y := by
  rw [transPoint,c.lineTrans,transPoint,c.bendShift,(bendHom c.hom x a).eval_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem backward (y : Vec k n) :
    eval (transPoint F x a (-1) y) F = J F x y ^ 3 * eval y (imageFive F x a) := by
  have e : J F (J F x y • y) x = J F x y ^ 3 * J F y x :=
    (homPolar c.hom x).eval_smul _ _
  rw [transPoint,c.expansion,c.hom.eval_smul,(secondHom c.hom x).eval_smul,e,fiveEval]
  rw [show J F x (J F x y • y) = J F x y ^ 2 by rw [Jdot,dotProduct_smul];simp [sq,Jdot],bendEval]
  ring

end Centre

end DimensionGrowth.SharpTest

