/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Filtration
import Mathlib.Tactic.Ring

/-! An endomorphism acting by a unit scalar on `I/I²` acts by its powers
on every graded piece. Krull intersection then detects injectivity. -/

@[expose] public noncomputable section
namespace DimensionGrowth.GeometricGroup

variable {A : Type*} [CommRing A] (I : Ideal A) (f : A →+* A) (c : A)

/-- A scalar first-order action determines the action on every power of
the ideal, modulo the next power. -/
theorem scalar_on_ideal_powers (first : ∀ x ∈ I, f x - c*x ∈ I^2)
    (n : ℕ) : ∀ x ∈ I^(n+1), f x - c^(n+1)*x ∈ I^(n+2) := by
  induction n with
  | zero => simpa using first
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have hfb : f b ∈ I := by
        have : f b - c*b ∈ I := (Ideal.pow_le_self (by decide)) (first b hb)
        simpa using I.add_mem this (I.mul_mem_left c hb)
      have h₁ := Ideal.mul_mem_mul (ih a ha) hfb
      have h₂ := Ideal.mul_mem_mul ((I^(n+1)).mul_mem_left (c^(n+1)) ha) (first b hb)
      have acc : (f a - c^(n+1)*a)*f b + (c^(n+1)*a)*(f b-c*b) ∈ I^(n+3) := by
        apply Ideal.add_mem
        · simpa only [← pow_succ] using h₁
        · simpa only [← pow_add] using h₂
      convert acc using 1
      rw [map_mul, pow_succ c (n+1)]
      ring
    · intro a b ha hb
      convert (I^(n+3)).add_mem ha hb using 1
      rw [map_add, mul_add]
      ring

/-- A Noetherian integral chart detects dominance at its augmentation
ideal from the linear action on first-order functions. -/
theorem injective_of_scalar_on_cotangent [IsDomain A] [IsNoetherianRing A]
    (proper : I ≠ ⊤) (ker : RingHom.ker f ≤ I) (unit : IsUnit c)
    (first : ∀ x ∈ I, f x - c*x ∈ I^2) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  have all (n : ℕ) : x ∈ I^(n+1) := by
    induction n with
    | zero => simpa using ker hx
    | succ n ih =>
      have h := scalar_on_ideal_powers I f c first n x ih
      rw [hx,zero_sub,Ideal.neg_mem_iff] at h
      obtain ⟨u,hu⟩ := unit.pow (n+1)
      rw [← hu] at h
      simpa using (I^(n+2)).mul_mem_left (↑(u⁻¹) : A) h
  have hi : x ∈ ⨅ n : ℕ, I^n := Ideal.mem_iInf.mpr fun n ↦ by
    cases n with
    | zero => simp
    | succ n => exact all n
  simpa [I.iInf_pow_eq_bot_of_isDomain proper] using hi

end DimensionGrowth.GeometricGroup
