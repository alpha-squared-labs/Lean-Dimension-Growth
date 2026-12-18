/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldBaseWeights
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FivefoldBaseWeights. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

theorem linearWidths {m : ℕ} {t η : ℝ} (p : Fin (m+1)) (w : Vec ℝ (m+1))
    {A H B μ s : ℝ} (hA : 1 ≤ A) (hH : 1 ≤ H) (hB : 1 ≤ B) (hμ : μ ≤ 1) (hs : 0 ≤ s)
    (weights : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (height : H ≤ B^μ)
    (budget : (∑ j ∈ Finset.univ.erase p, w j) ≤ s) (exponent : μ*s ≤ t-η) :
    let T i := A*B*(A*H)^(w i)
    (∀ i, B ≤ T i ∧ T i ≤ (A*A)*B^2) ∧
      (∏ j ∈ Finset.univ.erase p, T j) ≤ (A^m*A^s)*B^((m:ℝ)+t-η) := by
  classical
  intro T
  have ap := zero_lt_one.trans_le hA
  have bp := zero_lt_one.trans_le hB
  have base := one_le_mul_of_one_le_of_one_le hA hH
  constructor
  · intro i
    have one := Real.one_le_rpow base (weights i).1
    have cap : (A*H)^(w i) ≤ A*B := calc
      _ ≤ A*H := (Real.rpow_le_rpow_of_exponent_le base (weights i).2).trans_eq (Real.rpow_one _)
      _ ≤ A*B := mul_le_mul_of_nonneg_left (height.trans ((Real.rpow_le_rpow_of_exponent_le hB hμ).trans_eq
        (Real.rpow_one _))) ap.le
    exact ⟨(le_mul_of_one_le_left bp.le hA).trans (le_mul_of_one_le_right (mul_nonneg ap.le bp.le) one),
      (mul_le_mul_of_nonneg_left cap (mul_nonneg ap.le bp.le)).trans_eq (by ring)⟩
  · have cost : H^s ≤ B^(t-η) := calc
      _ ≤ (B^μ)^s := Real.rpow_le_rpow (zero_le_one.trans hH) height hs
      _ = B^(μ*s) := (Real.rpow_mul bp.le ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB exponent
    change (∏ j ∈ Finset.univ.erase p, A*B*(A*H)^(w j)) ≤ _
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]
    change (A*B)^m * (∏ j ∈ Finset.univ.erase p, (A*H)^(w j)) ≤ (A^m*A^s)*B^((m:ℝ)+t-η)
    rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le base)]
    calc
      _ ≤ (A*B)^m*(A*H)^s := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le base budget)
        (pow_nonneg (mul_nonneg ap.le bp.le) _)
      _ ≤ (A*B)^m*(A^s*B^(t-η)) := by
        rw [Real.mul_rpow ap.le (zero_le_one.trans hH)]
        gcongr
      _ = _ := by rw [mul_pow,add_sub_assoc,Real.rpow_add bp,Real.rpow_natCast]; ring

end DimensionGrowth.SharpHeavy
