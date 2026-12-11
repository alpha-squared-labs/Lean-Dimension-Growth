/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels

/-! The inverse finite transform of the opposite two-scalar term, with
and without the original endpoint mask. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n : ℕ}

/-- Before applying the mask, the physical opposite-scalar kernel depends
only on whether the two cubic values coincide. -/
def oppositePhysicalKernel (F : Poly k n) (h x : Vec k n) : ℝ :=
  (if eval (x+h) F=eval x F then (Fintype.card k:ℝ)⁻¹ else 0) - (Fintype.card k:ℝ)⁻¹^2

theorem scalarPiece_opposite_physical (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (F : Poly k n) (S : Set (Vec k n)) (h l : Vec k n) :
    scalarPiece ψ F S (fun _ _ a r ↦ r≠0 ∧ a = -r) h l =
      singleFT ψ (fun x ↦ if appendMask S h x then (oppositePhysicalKernel F h x:ℂ) else 0) l := by
  classical
  let q := (Fintype.card k:ℂ)
  let summand (r : k) (x : Vec k n) := if appendMask S h x ∧ r≠0 then
    ψ ((-r)*eval x F + r*eval (x+h) F + dot l x) else 0
  have unique (r : k) :
      (∑ a : k, phaseSum ψ {x | appendMask S h x ∧ (r≠0 ∧ a = -r)}
        (fun x ↦ a*eval x F+r*eval (x+h) F+dot l x))=∑ x, summand r x := by
    unfold phaseSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single (-r)]
    · by_cases inside : appendMask S h x <;> by_cases zero : r=0 <;> simp [inside,zero,summand]
    · intro a _ elsewhere
      simp [elsewhere]
    · simp
  have scalars (t : k) : (∑ r : k, if r=0 then 0 else ψ (r*t)) = (if t=0 then q else 0)-1 := by
    have full := AddChar.sum_mulShift t (AddChar.IsPrimitive.of_ne_one nontriv)
    have one : (∑ r : k, if r=0 then ψ (r*t) else 0)=1 := by simp
    apply eq_sub_of_add_eq
    rw [←one,←Finset.sum_add_distrib,←show (∑ r : k,ψ (r*t))=(if t=0 then q else 0) by
      simpa only [q,Nat.cast_ite,Nat.cast_zero] using full]
    exact Finset.sum_congr rfl fun r _ ↦ by by_cases z : r=0 <;> simp [z]
  rw [scalarPiece,Finset.sum_comm]
  simp_rw [unique]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases inside : appendMask S h x
  · let t := eval (x+h) F-eval x F
    have phase (r : k) : summand r x = (if r=0 then 0 else ψ (r*t))*ψ (dot l x) := by
      by_cases z : r=0
      · simp [summand,z]
      · simp only [summand,inside,z,ne_eq,not_false_eq_true,and_self,ite_true,ite_false]
        rw [←AddChar.map_add_eq_mul]
        dsimp [t]; congr 1; ring
    simp_rw [phase]
    rw [←Finset.sum_mul,scalars]
    simp only [inside,ite_true]
    have qn : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    by_cases equal : eval (x+h) F=eval x F
    · simp only [t,sub_eq_zero,equal,ite_true,oppositePhysicalKernel,Complex.ofReal_sub,
        Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast]
      change q⁻¹^2*((q-1)*ψ (dot l x))=(q⁻¹-q⁻¹^2)*ψ (dot l x)
      field_simp
    · simp [t,sub_eq_zero,equal,oppositePhysicalKernel,q]
  · simp [summand,inside]

end DimensionGrowth
