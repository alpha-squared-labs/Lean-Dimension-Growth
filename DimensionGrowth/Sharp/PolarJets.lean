/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.HyperplaneTest
public import DimensionGrowth.Sharp.QuinticTest
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}

def J (F : Poly k n) (y v : Vec k n) := eval y (polar F v)

theorem Jdot (F : Poly k n) (y v : Vec k n) : J F y v = gradientAt F y ⬝ᵥ v := by
  rw [dotProduct_comm]
  simp [J,polar,gradientAt,dotProduct,smul_eval]

theorem eulerJ (hom : F.IsHomogeneous d) (y : Vec k n) : J F y y = (d:k) * eval y F := by
  have e := congrArg (eval y) hom.sum_X_mul_pderiv
  simpa [J,polar,smul_eval] using e

theorem homPolar (hom : F.IsHomogeneous d) (v : Vec k n) :
    (polar F v).IsHomogeneous (d-1) := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  rw [smul_eq_C_mul]
  exact (show (pderiv i F).IsHomogeneous (d-1) from hom.pderiv).C_mul _

theorem commutePolar (F : Poly k n) (u v : Vec k n) :
    polar (polar F u) v = polar (polar F v) u := by
  simp only [polar,map_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [(pderiv j).map_smul,(pderiv i).map_smul,pderiv_comm,smul_comm]

theorem Jmul (F G : Poly k n) (y v : Vec k n) :
    J (F*G) y v = J F y v * eval y G + eval y F * J G y v := by
  simp only [J,polar,map_sum,smul_eval,pderiv_mul,map_add,map_mul,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem JX (i : Fin n) (y v : Vec k n) : J (X i) y v = v i := by
  simp [J,polar,pderiv_X,Pi.single_apply,smul_eval]

@[simp] theorem JC (a : k) (y v : Vec k n) : J (C a) y v = 0 := by
  simp [J,polar]

theorem Jsub (F G : Poly k n) (y v : Vec k n) : J (F-G) y v = J F y v - J G y v := by
  simp [J,polar,smul_sub,Finset.sum_sub_distrib]

theorem Jadd (F G : Poly k n) (y v : Vec k n) : J (F+G) y v = J F y v + J G y v := by
  simp [J,polar,smul_add,Finset.sum_add_distrib]

def pull (L : Fin m → Poly k n) (F : Poly k m) : Poly k n := aeval L F

theorem evPull (L : Fin m → Poly k n) (F : Poly k m) (x : Vec k n) :
    eval x (pull L F) = eval (fun i ↦ eval x (L i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq => simp [pull] at *
                     rw [hp,hq]
  | mul_X p i h => simp [pull] at *
                   simp only [h,true_or,or_true,eq_self]

theorem Jpull (L : Fin m → Poly k n) (F : Poly k m) (x v : Vec k n) :
    J (pull L F) x v = J F (fun i ↦ eval x (L i)) (fun i ↦ J (L i) x v) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [pull]
  | add p q hp hq =>
    rw [show pull L (p+q) = pull L p + pull L q from map_add ..,Jadd,hp,hq,Jadd]
  | mul_X p i hp =>
    rw [show pull L (p*X i) = pull L p * L i by simp [pull],Jmul,hp,evPull,Jmul,JX,eval_X]

end DimensionGrowth.SharpTest

