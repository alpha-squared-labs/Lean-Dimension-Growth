/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.TangentPlane
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}

variable [CharZero k]

theorem primitiveAlong (p : Polynomial k) (c : p.eval 0 = eval y F)
    (der : ∀ t : k, p.derivative.eval t = J F (y+t • x) x) (t : k) :
    eval (y+t • x) F = p.eval t := by
  obtain ⟨q,ev,eq⟩ := affineLine_polar_evaluation F y x
  have e : Polynomial.derivative (q-p) = 0 := by
    apply Polynomial.funext
    intro a
    rw [map_sub,Polynomial.eval_sub,eq,der,Polynomial.eval_zero]
    exact sub_self _
  have val := Polynomial.eq_C_of_derivative_eq_zero e
  have z := congrArg (Polynomial.eval 0) val
  rw [Polynomial.eval_sub,ev,zero_smul,add_zero,c,sub_self,Polynomial.eval_C] at z
  rw [←z,map_zero,sub_eq_zero] at val
  rw [←ev,val]

theorem fixedAlong (zero : polar F x = 0) (y : Vec k n) (t : k) :
    eval (y+t • x) F = eval y F := by
  rw [primitiveAlong (F:=F) (x:=x) (y:=y) (Polynomial.C (eval y F)) (by simp)
    (by simp [J,zero]),Polynomial.eval_C]

theorem Jswap (F : Poly k n) (v u y : Vec k n) : J (polar F v) y u = J (polar F u) y v := by
  unfold J
  rw [commutePolar]

theorem Jconstant (hom : F.IsHomogeneous 1) (y v : Vec k n) : J F y v = eval v F := by
  have h := homPolar hom v
  have e (z : Vec k n) : eval (0 : Vec k n) (polar F v) = J F z v := by
    simpa [J] using h.eval_smul (0:k) z
  rw [←e y,e v,eulerJ hom,Nat.cast_one,one_mul]

theorem quadSym (hom : F.IsHomogeneous 2) (y v : Vec k n) : J F y v = J F v y := by
  have p (x : Vec k n) : (polar F x).IsHomogeneous 1 := homPolar hom x
  change eval y (polar F v) = eval v (polar F y)
  rw [←Jconstant (p v) y y,Jswap,Jconstant (p y)]

theorem linearStep (s : k) (eq : ∀ t : k, J F (y+t • x) x = s) (t : k) :
    eval (y+t • x) F = eval y F + t*s := by
  let p := Polynomial.C (eval y F) + Polynomial.X * Polynomial.C s
  rw [primitiveAlong (F:=F) (x:=x) (y:=y) p (by simp [p]) (by simp [p,eq])]
  simp [p];ring

theorem quadLine (hom : F.IsHomogeneous 2) (x y : Vec k n) (t : k) :
    eval (y+t • x) F = eval y F + t * J F y x + t^2 * eval x F := by
  let p := Polynomial.C (eval y F) + Polynomial.X * Polynomial.C (J F y x) +
    Polynomial.X^2 * Polynomial.C (eval x F)
  have der (a : k) : p.derivative.eval a = J F (y+a • x) x := by
    have e : J F (y+a • x) x = J F y x + a*((2:k)*eval x F) := by
      rw [quadSym hom,quadSym hom y,Jdot,Jdot,dotProduct_add,dotProduct_smul,←Jdot,←Jdot,eulerJ hom]
      simp
    rw [e]
    simp [p,Polynomial.derivative_mul,Polynomial.derivative_pow]
    ring
  rw [primitiveAlong p (by simp [p]) der]
  simp [p];ring

end DimensionGrowth.SharpTest

