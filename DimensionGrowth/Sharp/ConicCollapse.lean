/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicFactor
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}
variable {L : Vec k 3 →ₗ[k] Vec k n} {A B : Poly k 3} {p q : Vec k 3}

def shear (L : Vec k 3 →ₗ[k] Vec k n) (a : Vec k n) (p : Vec k 3) (B : Poly k 3) (w : Vec k 3) :=
  J B p w / eval p B - 3*(a ⬝ᵥ L w)

def collapse (L : Vec k 3 →ₗ[k] Vec k n) (a : Vec k n) (p : Vec k 3) (B : Poly k 3) :
    Vec k 3 →ₗ[k] Vec k n where
  toFun w := L w + shear L a p B w • L p
  map_add' w z := by
    simp only [shear,Jdot,map_add,dotProduct_add,add_div,mul_add]
    module
  map_smul' t w := by
    simp only [shear,Jdot,map_smul,dotProduct_smul,RingHom.id_apply,smul_eq_mul,mul_div_assoc]
    module

namespace Through
variable (h : Through F a L p A B)
include h

theorem collapseZero : collapse L a p B p = 0 := by
  have e : shear L a p B p = -1 := by
    rw [shear,eulerJ h.right,h.centre.scale,mul_div_cancel_right₀ _ h.off]
    norm_num
  change L p + shear L a p B p • L p = 0
  rw [e,neg_one_smul,add_neg_cancel]

theorem collapseRank : finrank k (collapse L a p B).range = 2 := by
  have ker : (collapse L a p B).ker = k ∙ p := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr h.collapseZero)
    intro w hw
    change L w + shear L a p B w • L p = 0 at hw
    exact Submodule.mem_span_singleton.mpr ⟨-shear L a p B w,
      h.inj (by rw [map_smul,neg_smul,←eq_neg_of_add_eq_zero_left hw])⟩
  have nz : p ≠ 0 := by
    have e := h.centre.scale
    rintro rfl
    simp at e
  have dim := (collapse L a p B).finrank_range_add_finrank_ker
  rw [ker,finrank_span_singleton nz,finrank_fin_fun] at dim
  omega

theorem collapseValue (on : eval q A = 0) :
    transPoint F (L p) a 1 (L q) = J F (L p) (L q) • collapse L a p B q := by
  have e : eval (L q) (bend F (L p) a) = J F (L p) (L q) * shear L a p B q := by
    rw [bendEval,h.quadraticEval,on,h.tangentEval,shear]
    have nz := h.off
    field_simp
    ring
  rw [transPoint,e,one_mul,mul_smul,←smul_add];rfl

theorem collapseOn (on : eval q A = 0) (ne : J A p q ≠ 0) :
    eval (collapse L a p B q) (imageFive F (L p) a) = 0 := by
  have e := h.centre.forward (L q)
  have z : eval (L q) F = 0 := by rw [←eval_linearPullback,h.fac,map_mul,on,zero_mul]
  rw [h.collapseValue on,(fiveHom h.centre.hom _ _).eval_smul,z,mul_zero,h.tangentEval] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (mul_ne_zero ne h.off))

theorem collapseAll (ne : J F (L p) (L q) ≠ 0) (w : Vec k 3) :
    eval (collapse L a p B w) (imageFive F (L p) a) = 0 := by
  rw [h.tangentEval] at ne
  have sm : gradientAt A p ≠ 0 := by
    intro bad
    rw [Jdot,bad,zero_dotProduct,zero_mul] at ne
    exact ne rfl
  rw [←eval_linearPullback]
  suffices linearPullback (collapse L a p B) (imageFive F (L p) a) = 0 by rw [this,map_zero]
  apply agreeOff (linNz sm)
  intro z nz
  rw [evLin,←Jdot] at nz
  let t := -eval z A / J A p z
  have on : eval (z+t • p) A = 0 := by
    rw [quadLine h.left,h.on,quadSym h.left,mul_zero,add_zero,div_mul_cancel₀ _ nz,add_neg_cancel]
  have e : J A p (z+t • p) ≠ 0 := by
    rw [Jdot,dotProduct_add,dotProduct_smul,←Jdot,←Jdot,eulerJ h.left,h.on];simpa
  have val := h.collapseOn on e
  rw [map_add,map_smul,h.collapseZero,smul_zero,add_zero] at val
  rwa [eval_linearPullback,map_zero]

end Through

end DimensionGrowth.SharpTest

