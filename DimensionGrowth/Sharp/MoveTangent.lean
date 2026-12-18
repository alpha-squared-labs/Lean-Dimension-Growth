/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConeFilter
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}

theorem Jsum {α : Type} (s : Finset α) (f : α → Poly k n) (x v : Vec k n) :
    J (∑ i ∈ s, f i) x v = ∑ i ∈ s, J (f i) x v := by
  induction s using Finset.induction_on with
  | empty => simp [J,polar]
  | @insert a s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,Jadd,ih]

theorem Jvan [Infinite k] {S : Submodule k (Vec k n)}
    (van : ∀ z ∈ S, eval z P = 0) (hx : x ∈ S) (hv : v ∈ S) : J P x v = 0 := by
  obtain ⟨p,ev,der⟩ := affineLine_polar_evaluation P x v
  have e : p = 0 := Polynomial.funext fun t ↦ by
    rw [ev,van _ (S.add_mem hx (S.smul_mem t hv)),Polynomial.eval_zero]
  simpa [e,J] using (der 0).symm

def tangent (F : Poly k n) (y : Vec k n) := flat (gradientAt F y)

def central (F : Poly k n) (y : Vec k n) :=
  ∀ z ∈ tangent F y, eval z (polar F y) = 0

theorem tangency : v ∈ tangent F y ↔ J F y v = 0 := by rw [Jdot];rfl

theorem hessianZero [CharZero k] (hom : F.IsHomogeneous d) (lo : 3 ≤ d)
    (on : eval y F = 0) (tip : central F y) (hv : J F y v = 0) :
    J (polar F v) y v = 0 := by
  have hy : y ∈ tangent F y := tangency.mpr (by rw [eulerJ hom,on,mul_zero])
  have mem := tangency.mpr hv
  have second : J (polar (polar F y) v) y v = 0 :=
    Jvan (fun z hz ↦ Jvan tip hz mem) hy mem
  change eval y (polar (polar (polar F y) v) v) = 0 at second
  rw [commutePolar F y v,commutePolar (polar F v) y v] at second
  have e := eulerJ (homPolar (homPolar hom v) v) y
  change J (polar (polar F v) v) y y = 0 at second
  rw [e] at second
  exact (mul_eq_zero.mp second).resolve_left (Nat.cast_ne_zero.mpr (by omega))

def sliding (F : Poly k n) (v u : Vec k n) (i : Fin n) : Poly k n :=
  C (v i)*polar F u - C (u i)*polar F v

def follow (F : Poly k n) (L : Fin n → Poly k n) :=
  ∑ i, X i * pull L (pderiv i F)

theorem evFollow (F : Poly k n) (L : Fin n → Poly k n) (y : Vec k n) :
    eval y (follow F L) = J F (fun i ↦ eval y (L i)) y := by
  simp [follow,J,polar,smul_eval,evPull]

theorem Jfollow (F : Poly k n) (L : Fin n → Poly k n) (y v : Vec k n) :
    J (follow F L) y v = J F (fun i ↦ eval y (L i)) v +
      J (polar F y) (fun i ↦ eval y (L i)) (fun i ↦ J (L i) y v) := by
  unfold follow
  rw [Jsum]
  simp only [Jmul,JX,evPull,Jpull,eval_X,Finset.sum_add_distrib]
  congr 1
  · simp [J,polar,smul_eval]
  unfold polar
  rw [Jsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_C_mul,Jmul,JC,eval_C,zero_mul,zero_add]

theorem slideEv (F : Poly k n) (y v u : Vec k n) :
    (fun i ↦ eval y (sliding F v u i)) = J F y u • v - J F y v • u := by
  ext i
  simp [sliding,J,mul_comm]

theorem followVanish (tip : central F y) (v u : Vec k n) :
    eval y (follow F (sliding F v u)) = 0 := by
  rw [evFollow,slideEv]
  apply tip
  rw [tangency,Jdot,dotProduct_sub,dotProduct_smul,dotProduct_smul,←Jdot,←Jdot]
  simp [mul_comm]

end DimensionGrowth.SharpTest

