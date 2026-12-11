/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.NumberTheory.Height.NumberField

/-! Homogeneous polynomial maps with fixed integral coefficients have
height constants uniform over all fields of definition. -/

public noncomputable section
open MvPolynomial Height AdmissibleAbsValues Multiset
namespace DimensionGrowth

/-- The sum of the coefficient lengths of the finitely many integral
forms, plus one, works as a base for the field-degree exponential. -/
theorem integerFormFamily_height {σ τ : Type} [Fintype σ] [Fintype τ] {d : ℕ}
    (P : τ → MvPolynomial σ ℤ) (hom : ∀ j, (P j).IsHomogeneous d) :
    ∃ c ≥ (1:ℝ), ∀ (L : Type) [Field L] [NumberField L] (x : σ → L),
      mulHeight (fun j ↦ aeval x (P j)) ≤ c^Module.finrank ℚ L * mulHeight x^d := by
  classical
  let len (j) : ℝ := ∑ m ∈ (P j).support, ((P j).coeff m).natAbs
  let c := 1+∑ j, len j
  have nonneg (j) : 0 ≤ len j := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have one : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ nonneg j)
  refine ⟨c,one,?_⟩
  intro L _ _ x
  rcases isEmpty_or_nonempty τ with empty | nonempty
  · simpa only [Height.mulHeight_eq_one_of_subsingleton] using
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (one_le_pow₀ (one_le_mulHeight x))
  let p (j) := MvPolynomial.map (Int.castRingHom L) (P j)
  have h (j) : (p j).IsHomogeneous d := (hom j).map _
  have coeff (j m) : (p j).coeff m = ((P j).coeff m : L) := coeff_map _ _ _
  have unit (v : nonarchAbsVal (K := L)) (j) :
      max (⨆ s : (p j).support, v.val ((p j).coeff s)) 1 = 1 := by
    apply max_eq_right
    apply Real.iSup_le _ zero_le_one
    intro s
    rw [coeff]
    exact (isNonarchimedean _ v.prop).apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val) v.val.map_neg
  have inf (v : AbsoluteValue L ℝ) (j) : (AddMonoidAlgebra.coeff (p j)).sum (fun _ a ↦ v a) ≤ c := by
    change ∑ m ∈ (p j).support, v ((p j).coeff m) ≤ c
    rw [show (p j).support = (P j).support from support_map_of_injective _ (Int.cast_injective)]
    calc _ ≤ len j := Finset.sum_le_sum fun m _ ↦ by
           rw [coeff,← v.apply_natAbs_eq]; exact v.apply_nat_le_self _
         _ ≤ ∑ i, len i := Finset.single_le_sum (fun i _ ↦ nonneg i) (Finset.mem_univ j)
         _ ≤ c := le_add_of_nonneg_left zero_le_one
  have bound : Height.mulHeightBound p ≤ c^Height.totalWeight L := by
    rw [Height.mulHeightBound_eq]
    simp only [unit,ciSup_const,finprod_one,mul_one]
    rw [← Multiset.prod_replicate,totalWeight,← Multiset.map_const']
    exact prod_map_le_prod_map₀ _ _ (fun v _ ↦ Real.iSup_nonneg fun _ ↦
      Finset.sum_nonneg (fun _ _ ↦ v.nonneg _)) (fun v _ ↦ ciSup_le (inf v))
  have ht := Height.mulHeight_eval_le h x
  rw [show (fun j ↦ aeval x (P j)) = (fun j ↦ eval x (p j)) from funext fun j ↦ by
    simp only [p,eval_map,aeval_def]; rfl]
  exact ht.trans (mul_le_mul_of_nonneg_right ((max_le bound (one_le_pow₀ one)).trans_eq
    (by rw [NumberField.totalWeight_eq_finrank])) (pow_nonneg (mulHeight_pos _).le _))

end DimensionGrowth
