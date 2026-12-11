/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic

/-! Lift a single congruence on a rational integer lattice to a saturated
hyperplane by adjoining the integral quotient. Its normal has height at
most the modulus. Projection back preserves independence and box widths. -/

public noncomputable section
open NumberField Module Matrix
open scoped BigOperators
namespace DimensionGrowth

/-- Uniform short independent columns in the kernel of a single additive
congruence. The positive widths are ordered and their product is O_n(p).
The congruence coefficients, including the zero vector, are unrestricted. -/
theorem rationalCongruence_frame (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ p : ℕ, [NeZero p] → ∀ h : Fin n → ZMod p,
    ∃ (z : Fin n → Vec ℤ n) (W : Fin n → ℝ), Monotone W ∧ (∀ i, 1 ≤ W i) ∧
      LinearIndependent ℚ (fun j i ↦ (z j i:ℚ)) ∧
      (∀ j, ∑ i, h i*(z j i:ZMod p) = 0) ∧ (∀ j i, |(z j i:ℝ)| ≤ W j) ∧
      ∏ j, W j ≤ C*p := by
  classical
  obtain ⟨D,pos,minima⟩ := hyperplaneMinima_le_normalHeight ℚ n
  let C := 2^n*max 1 D
  refine ⟨C,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_max_left ..),?_⟩
  intro p _ h
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let a : Vec ℚ (n+1) := Fin.cons (p:ℚ) (fun i ↦ ((h i).val:ℚ))
  have nz : a ≠ 0 := fun e ↦ (Nat.cast_ne_zero.mpr hp.ne' : (p:ℚ) ≠ 0) (congrFun e 0)
  have height : Height.mulHeight a ≤ p := by
    apply height_of_integralWidth a (by exact_mod_cast hp)
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨isIntegral_natCast p,fun v ↦ ?_⟩
      change (v (p:ℚ))^finrank ℚ ℚ ≤ _
      rw [finrank_self,pow_one,v.map_natCast]
    | succ i =>
      refine ⟨isIntegral_natCast (h i).val,fun v ↦ ?_⟩
      change (v ((h i).val:ℚ))^finrank ℚ ℚ ≤ _
      rw [finrank_self,pow_one,v.map_natCast]
      exact_mod_cast (ZMod.val_lt (h i)).le
  let U := LinearMap.ker (dotProductEquiv ℚ (Fin (n+1)) a)
  have rank : finrank ℚ U = n := by
    have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv ℚ _).map_ne_zero_iff.mpr nz)
    simpa only [finrank_fin_fun,Nat.add_right_cancel_iff] using dim
  obtain ⟨basis,fit⟩ := relativeMinimumBasis U
  let b := basis.reindex (finCongr rank)
  let W (j : Fin n) := 2*relMinimum U (j.val+1)
  have box (j : Fin n) : (b j : Vec ℚ (n+1)) ∈ integralBox ℚ _ (W j) := by
    simpa only [W,b,Basis.reindex_apply,finCongr_symm,finCongr_apply,Fin.val_cast] using
      fit ((finCongr rank).symm j)
  choose t ht using fun j i ↦ IsIntegrallyClosed.isIntegral_iff.mp ((box j).1 i)
  have eq (j : Fin n) (i) : (t j i:ℚ) = (b j).val i := ht j i
  let z (j i : Fin n) := t j i.succ
  let tail : U →ₗ[ℚ] Vec ℚ n :=
    { toFun := fun x i ↦ x.val i.succ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have injective : Function.Injective tail := by
    apply (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_))
    intro x zero
    have on : a ⬝ᵥ x.val = 0 := x.property
    have vanish (i : Fin n) : x.val i.succ = 0 := congrFun zero i
    simp only [a,dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,vanish,mul_zero,
      Finset.sum_const_zero,add_zero] at on
    have pivot := (mul_eq_zero.mp on).resolve_left (Nat.cast_ne_zero.mpr hp.ne')
    apply Subtype.ext
    exact funext (Fin.cases pivot (fun i ↦ congrFun zero i))
  have lin : LinearIndependent ℚ (fun j i ↦ (z j i:ℚ)) := by
    have eqfun : (fun j i ↦ (z j i:ℚ)) = tail ∘ b := funext fun j ↦ funext fun i ↦ eq j i.succ
    rw [eqfun]
    exact b.linearIndependent.map' tail (LinearMap.ker_eq_bot.mpr injective)
  have modEq (j) : ∑ i, h i*(z j i:ZMod p) = 0 := by
    have on : a ⬝ᵥ (b j).val = 0 := (b j).property
    simp only [a,dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at on
    have integral : (p:ℤ)*t j 0 + ∑ i, ((h i).val:ℤ)*z j i = 0 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      simpa only [Fin.tail,dotProduct,z,eq] using on
    simpa using congrArg (Int.castRingHom (ZMod p)) integral
  refine ⟨z,W,fun i j hij ↦ mul_le_mul_of_nonneg_left
    (relMinimum_mono U (by omega) (by rw [rank]; exact j.isLt)) (by norm_num),
    fun i ↦ ?_,lin,modEq,fun j i ↦ ?_,?_⟩
  · have h := relMinimum_one_le U (j := i.val+1) (by omega) (by rw [rank]; exact i.isLt)
    dsimp only [W]; linarith
  · have h := (box j).2 i.succ Rat.infinitePlace
    rw [← eq,finrank_self,pow_one,Rat.infinitePlace_apply] at h
    simpa [z] using h
  · have prod := minima a nz
    change (∏ j : Fin (finrank ℚ U), relMinimum U (j.val+1)) ≤ D*Height.mulHeight a at prod
    rw [rank] at prod
    simp only [W,Finset.prod_mul_distrib,Fin.prod_const]
    calc
      _ ≤ 2^n*(D*Height.mulHeight a) := mul_le_mul_of_nonneg_left prod (by positivity)
      _ ≤ 2^n*(max 1 D*(p:ℝ)) := mul_le_mul_of_nonneg_left (mul_le_mul (le_max_right ..) height
        (Height.mulHeight_pos _).le (zero_le_one.trans (le_max_left ..))) (by positivity)
      _ = _ := (mul_assoc ..).symm
end DimensionGrowth
