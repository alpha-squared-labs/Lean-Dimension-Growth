/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuinticImage
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}
variable {L : Vec k 3 →ₗ[k] Vec k n} {A B : Poly k 3} {p q : Vec k 3}

structure Through (F : Poly k n) (a : Vec k n) (L : Vec k 3 →ₗ[k] Vec k n)
    (p : Vec k 3) (A B : Poly k 3) : Prop where
  centre : Centre F (L p) a
  inj : Function.Injective L
  left : A.IsHomogeneous 2
  right : B.IsHomogeneous 2
  prime : Irreducible A
  on : eval p A = 0
  off : eval p B ≠ 0
  fac : linearPullback L F = A*B

theorem Jrestrict (L : Vec k m →ₗ[k] Vec k n) (F : Poly k n) (w t : Vec k m) :
    J (linearPullback L F) w t = J F (L w) (L t) := by
  rw [J,polar_linearPullback,eval_linearPullback];rfl

theorem chooseResidual (c : Centre F (L p) a) (inj : Function.Injective L)
    (ha : A.IsHomogeneous 2) (ia : Irreducible A) (on : eval p A = 0)
    (dvd : A ∣ linearPullback L F) (ne : J F (L p) (L q) ≠ 0) :
    ∃ B, Through F a L p A B := by
  rw [←Jrestrict] at ne
  have nz : linearPullback L F ≠ 0 := by intro e; simp [e,J,polar] at ne
  obtain ⟨D,fac⟩ := dvd
  have nd := right_ne_zero_of_mul (fac ▸ nz : A*D≠0)
  have h := homogeneous_linearPullback L c.hom
  have d := h.totalDegree nz
  rw [fac,totalDegree_mul_of_isDomain ia.ne_zero nd,ha.totalDegree ia.ne_zero] at d
  have eq := topProduct h fac (by rw [ha.totalDegree ia.ne_zero];decide) (by omega)
    (by rwa [ha.totalDegree ia.ne_zero])
  rw [ha.totalDegree ia.ne_zero,homogeneousComponent_eq_self ha,show D.totalDegree=2 by omega] at eq
  refine ⟨_,c,inj,ha,homogeneousComponent_mem _ _,ia,on,?_,eq⟩
  rw [eq,Jmul,on,zero_mul,add_zero] at ne
  exact right_ne_zero_of_mul ne

namespace Through

variable (h : Through F a L p A B)
include h

theorem tangentEval (w : Vec k 3) : J F (L p) (L w) = J A p w * eval p B := by
  rw [←Jrestrict,h.fac,Jmul,h.on,zero_mul,add_zero]

theorem quadraticEval (w : Vec k 3) :
    eval (L w) (second F (L p)) = eval w A * eval p B + J A p w * J B p w := by
  have z : eval (L w) F = eval w A * eval w B := by rw [←eval_linearPullback,h.fac,map_mul]
  have eq (t : k) :
      eval (L w+t • L p) F = (eval w A+t*J A p w)*(eval w B+t*J B p w+t^2*eval p B) := by
    rw [←map_smul,←map_add,←eval_linearPullback,h.fac,map_mul,quadLine h.left,quadLine h.right,
      h.on,mul_zero,add_zero,quadSym h.left,quadSym h.right]
  have e := eq 1
  have f := eq (-1)
  rw [h.centre.expansion,z] at e f
  linear_combination (e+f)/2

theorem bendNonzero (ne : J F (L p) (L q) ≠ 0) : curved F (L p) := by
  rw [h.tangentEval] at ne
  have sm : gradientAt A p ≠ 0 := by
    intro e
    rw [Jdot,e,zero_dotProduct,zero_mul] at ne
    exact ne rfl
  obtain ⟨z,hz,nz⟩ := noHyperplane h.prime (h.left.totalDegree h.prime.ne_zero).ge sm
  have j := (Jdot A p z).trans hz
  exact ⟨L z,by rw [h.tangentEval,j,zero_mul],
    by rw [h.quadraticEval,j,zero_mul,add_zero];exact mul_ne_zero nz h.off⟩

end Through

end DimensionGrowth.SharpTest

