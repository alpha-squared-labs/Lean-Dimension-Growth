/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuinticShift
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d : ℕ} {F G P : Poly k n} {x y u v : Vec k n}
variable [CharZero k] {a : Vec k n}

theorem Centre.fullFive (c : Centre F x a) (full : ∀ v, polar F v = 0 → v = 0)
    (v : Vec k n) (tip : polar (imageFive F x a) v = 0) : v = 0 := by
  have h : Centre.down x a v = 0 := by
    apply full
    apply agreeOff (G:=ell F x) (linNz c.sm)
    intro y nz
    rw [map_zero]
    rw [evEll] at nz
    have ne : J F x (transPoint F x a 1 y) ≠ 0 := by rw [c.lineTrans];exact pow_ne_zero _ nz
    have e := c.backVertex tip _ ne
    rw [c.inverse,J,(homPolar c.hom _).eval_smul] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (pow_ne_zero _ nz))
  have z : a ⬝ᵥ v = 0 := by
    have e := congrArg (fun t ↦ a ⬝ᵥ t) h
    dsimp only [Centre.down] at e
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,c.scale,dotProduct_zero] at e
    simp only [smul_eq_mul] at e
    linear_combination -e
  rw [Centre.down,z,mul_zero,zero_smul,sub_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticQuinticImage : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n} {x a : Vec k n},
    Centre F x a → Irreducible F → (∀ v, polar F v = 0 → v = 0) → curved F x →
    Irreducible (imageFive F x a) ∧ ∀ v, polar (imageFive F x a) v = 0 → v = 0

theorem Result.quarticQuinticImage : Claim.quarticQuinticImage := by
  intro k _ _ n F x a c irr full hit
  exact ⟨c.fiveIrred irr hit,c.fullFive full⟩

end DimensionGrowth
