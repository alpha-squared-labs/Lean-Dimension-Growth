/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Reductions
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeHeights
import Mathlib.GroupTheory.IndexNSmul

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.InvariantVertexMinima
public import DimensionGrowth.Sharp.StrictPlane
import Mathlib.Tactic

/-! Exact endpoint. Adapted from InvariantVertexMinima. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth


def Claim.cubicTwoDirections : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A κ : ℝ), 1 ≤ A → 0 < κ → 3 ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → ¬ singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B →
      ((3 ≤ finrank K E ∧ planeHeight E ≤ A*B^((finrank K E : ℝ)/3-κ)) ∨
       (∃ D ≤ E, finrank K D = 2 ∧ relMinimum D 2 ≤ A*B^(1/5:ℝ))) →
      CardBound (zeroBox F B) (C*B^((n : ℝ)-2))

theorem Result.cubicTwoDirections : Claim.cubicTwoDirections := by
  intro K _ _ n A κ ha hk hn
  let η := min (1/100) (κ/(2*((n:ℝ)+1)))
  have hp : 0 < η := by dsimp [η]; positivity
  have he : η ≤ 1/100 := min_le_left ..
  obtain ⟨m,hm,select⟩ := smallHeight_twoMinimaPlane DimensionGrowth.latticeMinima K n A ha
  let M := max m (A^2)
  have mm : m ≤ M := le_max_left ..
  have am := hm.trans mm
  obtain ⟨C,hc,count⟩ := sharpTwoPlane K n M η (ha.trans am) hp he hn
  refine ⟨C,hc,?_⟩
  intro F H E B geo normal hb coeff inv free cases
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have ap := zero_lt_one.trans_le ha
  have mp := ap.trans_le hm
  have cap : coeffHeight F ≤ M*B^M := coeff.trans
    (mul_le_mul am (Real.rpow_le_rpow_of_exponent_le one am) (by positivity) (ap.le.trans am))
  rcases cases with ⟨rank,height⟩|⟨D,sub,dim,width⟩
  · have le : (finrank K E:ℝ) ≤ n := by exact_mod_cast E.finrank_le.trans_eq (finrank_fin_fun K)
    have small := (le_div_iff₀ (by positivity : 0 < 2*((n:ℝ)+1))).mp
      (show η ≤ κ/(2*((n:ℝ)+1)) from min_le_right ..)
    have cut : planeHeight E ≤ A*(B^(1-6*η))^((finrank K E:ℝ)/3) := by
      rw [← Real.rpow_mul bp.le]
      apply height.trans
      apply mul_le_mul_of_nonneg_left _ ap.le
      apply Real.rpow_le_rpow_of_exponent_le one
      nlinarith [mul_le_mul_of_nonneg_left le hp.le]
    obtain ⟨D,sub,dim,prod,weight,_⟩ := select E _ (by positivity) rank cut
    refine count F H E D B geo normal hb cap inv free sub dim
      (prod.trans (mul_le_mul_of_nonneg_right mm (by positivity))) (weight.trans ?_)
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul bp.le]
    exact mul_le_mul mm (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (by positivity) (mp.le.trans mm)
  · have pp := relMinimum_one_le D le_rfl (by omega)
    have pq := relMinimum_mono D (by decide : 1 ≤ 2) dim.ge
    have wp : 0 ≤ relMinimum D 1 := zero_le_one.trans pp
    have limit : relMinimum D 1 * relMinimum D 2 ≤ M*B^(2/5:ℝ) := calc
      _ ≤ (A*B^(1/5:ℝ))*(A*B^(1/5:ℝ)) := mul_le_mul (pq.trans width) width (wp.trans pq) (by positivity)
      _ = A^2*(B^(1/5:ℝ)*B^(1/5:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add bp,show (1:ℝ)/5+1/5 = 2/5 by norm_num]
        exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
    have root : Real.sqrt (relMinimum D 1) ≤ relMinimum D 1 := by
      nlinarith [Real.sq_sqrt wp,Real.sqrt_nonneg (relMinimum D 1)]
    apply count F H E D B geo normal hb cap inv free sub dim
    · exact limit.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (mp.le.trans mm))
    · exact (mul_le_mul_of_nonneg_right root (wp.trans pq)).trans (limit.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (mp.le.trans mm)))

end DimensionGrowth
