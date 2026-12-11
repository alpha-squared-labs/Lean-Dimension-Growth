/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.CubicPhaseCoordinates
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! In characteristic two the derivative of a cubic along a translation
is additive up to a constant. Its character can be trivial at at most
four translations, as seen by squaring its scalar frequency. -/

public noncomputable section
open scoped Classical Polynomial
open Polynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem scalarPhase_norm_sq (ψ : AddChar k ℂ) (f : k → k) :
    (↑(‖∑ x : k, ψ (f x)‖^2) : ℂ) = ∑ t : k, ∑ y : k, ψ (f (t+y)-f y) := by
  simp only [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,Finset.sum_mul,Finset.mul_sum,
    AddChar.starComp_apply (CharP.char_is_prime k (ringChar k)).pos,AddChar.inv_apply,
    ←AddChar.map_add_eq_mul,←sub_eq_add_neg]
  calc
    ∑ y : k, ∑ x : k, ψ (f x-f y) = ∑ y : k, ∑ t : k, ψ (f (t+y)-f y) := by
      apply Finset.sum_congr rfl
      intro y _
      exact (Equiv.sum_comp (Equiv.addRight y) (fun x ↦ ψ (f x-f y))).symm
    _ = _ := Finset.sum_comm

private theorem squareCharacter (ψ : AddChar k ℂ) (nt : ψ≠1) [CharP k 2] :
    ∃ r : k, ∀ x : k, ψ (x^2)=ψ (r*x) := by
  have bij := (Fintype.bijective_iff_injective_and_card ψ.mulShift).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one nt),AddChar.card_eq.symm⟩
  obtain ⟨r,eq⟩ := bij.surjective (ψ.compAddMonoidHom (frobenius k 2).toAddMonoidHom)
  exact ⟨r,fun x ↦ (DFunLike.congr_fun eq x).symm⟩

private theorem cubic_difference_support [CharP k 2] (a r : k) (na : a≠0)
    (h : k → k) (hs : ∀ t, (h t)^2=a*t) :
    (Finset.univ.filter (fun t : k ↦ r*h t+a*t^2=0)).card ≤ 4 := by
  let P : k[X] := X^4-C (r^2/a)*X
  have degree : P.natDegree=4 := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt,Polynomial.natDegree_X_pow]
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (by simp)
  have nonzero : P≠0 := fun e ↦ by simp [e] at degree
  rw [←degree]
  apply Polynomial.card_le_degree_of_subset_roots
  intro t ht
  have vanish := (Finset.mem_filter.mp ht).2
  have eq : r*h t=-(a*t^2) := eq_neg_of_add_eq_zero_left vanish
  have eqsq := congrArg (fun x : k ↦ x^2) eq
  simp only [mul_pow,neg_sq,hs] at eqsq
  apply (Polynomial.mem_roots nonzero).mpr
  simp only [Polynomial.IsRoot,P,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C]
  have root := (mul_eq_zero.mp (show a*(a*t^4-r^2*t)=0 by linear_combination -eqsq)).resolve_left na
  field_simp
  linear_combination root

/-- The sharp one-variable cubic estimate over every finite field of
characteristic two, including all quadratic, linear and constant terms. -/
theorem cubicCharacterSum_charTwo (ψ : AddChar k ℂ) (nt : ψ≠1) (char : ringChar k=2)
    (a b c d : k) (na : a≠0) : ‖cubicCharacterSum ψ a b c d‖ ≤ 2*Real.sqrt (residueSize k) := by
  let _ : CharP k 2 := char ▸ ringChar.charP k
  have two : (2:k)=0 := by exact_mod_cast CharP.cast_eq_zero k 2
  obtain ⟨r,character⟩ := squareCharacter ψ nt
  let h (t : k) := (frobeniusEquiv k 2).symm (a*t)
  have hs (t : k) : (h t)^2=a*t := frobeniusEquiv_symm_pow_p ..
  let coeff (t : k) := r*h t+a*t^2
  let f := cubicValue a b c d
  let constant (t : k) := a*t^3+b*t^2+c*t
  have diff (t y : k) : f (t+y)-f y=constant t+((h t*y)^2+(a*t^2)*y) := by
    simp only [mul_pow,hs,constant,f,cubicValue]
    linear_combination (a*t^2*y+a*t*y^2+b*t*y)*two
  have phase (t y : k) : ψ (f (t+y)-f y)=ψ (constant t)*ψ (y*coeff t) := by
    rw [diff,ψ.map_add_eq_mul (constant t) _]
    apply congrArg (fun z : ℂ ↦ ψ (constant t)*z)
    rw [ψ.map_add_eq_mul ((h t*y)^2) _,character,←AddChar.map_add_eq_mul]
    apply congrArg ψ
    dsimp only [coeff]
    ring
  have row (t : k) : ‖∑ y : k, ψ (f (t+y)-f y)‖ =
      if coeff t=0 then (Fintype.card k:ℝ) else 0 := by
    simp_rw [phase]
    rw [←Finset.mul_sum,AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt)]
    split_ifs <;> simp [AddChar.norm_apply]
  have size := cubic_difference_support a r na h hs
  have sum := norm_sum_le Finset.univ (fun t : k ↦ ∑ y : k, ψ (f (t+y)-f y))
  rw [←scalarPhase_norm_sq,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at sum
  simp_rw [row] at sum
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at sum
  have bound : ‖cubicCharacterSum ψ a b c d‖^2 ≤ 4*(residueSize k) :=
    sum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size) (Nat.cast_nonneg _))
  have q := Real.sq_sqrt (show 0≤residueSize k from Nat.cast_nonneg _)
  nlinarith only [bound,q,Real.sqrt_nonneg (residueSize k),norm_nonneg (cubicCharacterSum ψ a b c d)]

end DimensionGrowth
