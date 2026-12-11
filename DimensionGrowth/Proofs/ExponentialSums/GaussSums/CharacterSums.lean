/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Analytic
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Matrix.Dual

/-! Orthogonality over arbitrary finite fields and the free variables in the Fourier sums. -/

public noncomputable section
open scoped BigOperators Matrix

namespace DimensionGrowth

variable {k : Type*} [Field k]

/-- A nonzero linear functional surjects onto the field. Its composition with a
nontrivial additive character therefore remains nontrivial. -/
theorem sum_char_linear {V : Type*} [AddCommGroup V] [Module k V] [Fintype V]
    (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (f : V →ₗ[k] k) [Decidable (f = 0)] :
    ∑ x, ψ (f x) = if f = 0 then (Fintype.card V : ℂ) else 0 := by
  split_ifs with hf
  · simp [hf]
  · obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
    obtain ⟨x, hx⟩ := (LinearMap.surjective_iff_ne_zero.mpr hf) a
    exact AddChar.sum_eq_zero_of_ne_one (ψ := ψ.compAddMonoidHom f.toAddMonoidHom)
      (AddChar.ne_one_iff.mpr ⟨x, by simpa [hx] using ha⟩)

theorem sum_char_dot [Fintype k] {n : ℕ} (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (v : Vec k n)
    [Decidable (v = 0)] :
    ∑ x : Vec k n, ψ (dot v x) = if v = 0 then (Fintype.card k : ℂ)^n else 0 := by
  classical
  let D := dotProductEquiv k (Fin n)
  change (∑ x, ψ (D v x)) = _
  rw [sum_char_linear ψ hψ]
  simp [D]

/-- Finite Fourier completion of an original lattice sum. For the correlation
take g(y) = g₀(y+h)g₀(y) and w(x) = w_B(x+h)w_B(x). The inner weight sums
over the original lifts, so no injectivity of reduction is required. -/
theorem finiteFourierCompletion [Fintype k] {n : ℕ} (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    {α : Type*} (U : Finset α) (red : α → Vec k n) (w : α → ℂ) (g : Vec k n → ℂ) :
    ∑ x ∈ U, w x * g (red x) =
      (∑ l : Vec k n, (∑ x ∈ U, w x * ψ (-dot l (red x))) * singleFT ψ g l) /
        (Fintype.card k:ℂ)^n := by
  classical
  have hinv (z : Vec k n) :
      ∑ l : Vec k n, ψ (-dot l z) * singleFT ψ g l = g z * (Fintype.card k:ℂ)^n := by
    simp_rw [singleFT, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp (y l : Vec k n) : ψ (-dot l z) * (g y * ψ (dot l y)) = g y * ψ (dot (y-z) l) := by
      rw [show dot (y-z) l = -dot l z + dot l y by
        change (∑ i, (y i-z i)*l i) = _
        simp only [sub_mul, Finset.sum_sub_distrib, dot]
        simp_rw [mul_comm (l _) _]
        abel, AddChar.map_add_eq_mul]
      ring
    simp_rw [hp, ← Finset.mul_sum, sum_char_dot ψ hψ, sub_eq_zero]
    simp
  apply (eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).mpr
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, hinv]

/-- The finite-field trace calculation for the archived `Claim.scalarDilation` counterexample.
For q = #k and λ = a^q, the sum with phase λ(t^q-t) jumps on a^q = a. -/
theorem frobeniusDifferenceSum {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E]
    [Algebra k E] [FiniteDimensional k E] (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (a : E)
    [Decidable (a ^ Fintype.card k = a)] :
    ∑ t : E, extendChar ψ (a^(Fintype.card k) * (t^(Fintype.card k) - t)) =
      if a^(Fintype.card k) = a then (Fintype.card E : ℂ) else 0 := by
  classical
  let q := Fintype.card k
  let Ψ := extendChar (E := E) ψ
  have hΨ : Ψ ≠ 1 := by
    obtain ⟨u, hu⟩ := AddChar.ne_one_iff.mp hψ
    obtain ⟨x, hx⟩ := Algebra.trace_surjective k E u
    exact AddChar.ne_one_iff.mpr ⟨x, by simpa [Ψ, extendChar, hx] using hu⟩
  have hpow (x : E) : Ψ (x^q) = Ψ x :=
    congrArg ψ (Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic k E) x)
  have hterm (t : E) : Ψ (a^q * (t^q-t)) = Ψ (t*(a-a^q)) := by
    rw [mul_sub, ← mul_pow, sub_eq_add_neg, AddChar.map_add_eq_mul, hpow, mul_sub,
      sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm t a, mul_comm t (a^q)]
  change (∑ t, Ψ (a^q * (t^q-t))) = _
  simp_rw [hterm]
  rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hΨ)]
  simp only [Nat.cast_ite, Nat.cast_zero, sub_eq_zero, eq_comm (a := a) (b := a^q)]
  by_cases h : a ^ Fintype.card k = a <;> simp [q, h]

private theorem dot_append {s b : ℕ} (l : Vec k (s+b)) (x : Vec k s) (y : Vec k b) :
    dot l (Fin.append x y) = dot (front l) x + dot (back l) y := by
  simp [dot, Fin.sum_univ_add, front, back]

private theorem singleFT_front [Fintype k] [DecidableEq k] (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    {s b : ℕ} (g : Vec k s → ℂ) (l : Vec k (s+b)) :
    singleFT ψ (fun x : Vec k (s+b) ↦ g (front x)) l =
      if back l = (0 : Vec k b) then (Fintype.card k:ℂ)^b * singleFT ψ g (front l) else 0 := by
  classical
  unfold singleFT
  rw [← (Fin.appendEquiv (α := k) s b).sum_comp, Fintype.sum_prod_type]
  change (∑ x : Vec k s, ∑ y : Vec k b, g (front (Fin.append x y)) *
    ψ (dot l (Fin.append x y))) = _
  have hfront (x : Vec k s) (y : Vec k b) : front (Fin.append x y) = x :=
    funext fun _ ↦ Fin.append_left ..
  simp_rw [hfront, dot_append, AddChar.map_add_eq_mul, ← mul_assoc, ← Finset.mul_sum,
    sum_char_dot ψ hψ]
  split_ifs <;> simp [Finset.mul_sum, mul_comm]

/-- Summing the free coordinates forces the corresponding frequencies to vanish,
for the ordinary transform and for the shifted correlation. -/
theorem freeCoordinates : Claim.freeCoordinates := by
  intro k _ _ _ ψ s b g h l hψ
  exact ⟨singleFT_front ψ hψ (fun x ↦ g (x + front h) * g x) l, singleFT_front ψ hψ g l⟩

end DimensionGrowth
