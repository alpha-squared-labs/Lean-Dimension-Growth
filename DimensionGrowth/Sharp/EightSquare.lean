/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightSquareHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldSquareCount

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightSquareCount
public import DimensionGrowth.Sharp.EightSquareHeight
import Mathlib.Tactic

/-! Exact endpoint. Adapted from EightWeightSquareCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpEight


theorem squareCount (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] {A : ℝ} (hA : 1 ≤ A) :
    sharp K 10 (eightWeightSquareBinary A) := by
  classical
  obtain ⟨D,hD,height⟩ := squareHeight K 10 hA
  obtain ⟨E,hE,minimum⟩ := minimumQuotientBox K 10 7
  let C := max (A*A) (E*D)
  have ep : 0 < E*D := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hE hD)
  have linear := SharpQuotient.linearCountSaved boxes lattice lin K 10 0 2 7 (by decide) (by decide) C (E*D) ep 3
  obtain ⟨N,hN,count⟩ := linear (1/200) (by norm_num)
  refine ⟨N,hN,?_⟩
  rintro F geo B hB ⟨rank,low,free,G,w,⟨L,sur,values,weights,_,frame⟩,block,q,hom,model,na,disc⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let σ := Tuple.sort w
  have ha : (q 0).IsHomogeneous 1 := by simpa [conicExponent] using hom 0
  have hb : (q 1).IsHomogeneous 1 := by simpa [conicExponent,Finsupp.degree_eq_sum,Fin.sum_univ_two] using hom 1
  obtain ⟨t,ab,ac⟩ := linearBinaryPencil_square ha hb na disc
  let Q := binarySquareMap L σ t
  obtain ⟨H,flag⟩ := eightWeight_squareFlag F G L sur values σ q t hom model na ab ac
  have budget := height F w L B (LinearMap.ker Q) H geo sur (squareBudget block) (by simpa using frame 1 le_rfl) flag bo low
  have ontoQ (z : Vec K 7) : ∃ x, Q x = z := by
    obtain ⟨x,_,h⟩ := binarySquareMap_lift sur σ t 0 z
    exact ⟨x,h⟩
  obtain ⟨T,R,unit,image,prod⟩ := minimum Q ontoQ
  have saved : (∏ i,R i) ≤ (E*D)*B^((2:ℝ)-1/200) :=
    prod.trans ((mul_le_mul_of_nonneg_left budget (zero_le_one.trans hE)).trans_eq (mul_assoc ..).symm)
  have cost : (∏ i,R i) ≤ (E*D)*B^2 := saved.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (2:ℝ)-1/200 ≤ 2)).trans_eq (Real.rpow_two B)) ep.le)
  obtain ⟨G',M,onto,eq,deg,ker,coord⟩ := binarySquare_linearQuotient F rank G L sur values σ q t model ab ac T
  let f := A*B*(A*coeffHeight F)^(w (σ 7))
  let widths : Vec ℝ 8 := Fin.cons f (fun i ↦ B*R i)
  have base : 1 ≤ A*coeffHeight F := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  have fmin : B ≤ f := (le_mul_of_one_le_left bp.le hA).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hA) bp.le) (Real.one_le_rpow base (weights.1 _).1))
  have cap : f ≤ C*B^3 := calc
    _ ≤ A*B*(A*coeffHeight F) := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le base (weights.1 _).2).trans_eq (Real.rpow_one _))
      (mul_nonneg (zero_le_one.trans hA) bp.le)
    _ ≤ A*B*(A*B) := by gcongr; exact low.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
    _ = (A*A)*B^2 := by ring
    _ ≤ C*B^3 := mul_le_mul (le_max_left ..) (pow_le_pow_right₀ bo (by decide)) (sq_nonneg B) (ep.le.trans (le_max_right ..))
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have long := quotientKernel_firstMinimum_of_shortFree L values (by omega) free hA bp.le
  rw [add_zero]
  apply count F geo B hB
  refine ⟨G',M,0,widths,onto,eq,deg,?_,ker ▸ long,?_,?_,?_⟩
  · rw [ker]; omega
  · rintro _ ⟨x,hx,rfl⟩ i
    rw [coord]
    cases i using Fin.cases with
    | zero => exact frame B bo ⟨x,hx,rfl⟩ (σ 7)
    | succ j => exact image B bo ⟨x,hx,rfl⟩ j
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨fmin,cap⟩
    | succ j =>
      have single : R j ≤ ∏ i,R i := by
        rw [← Finset.prod_erase_mul _ R (Finset.mem_univ j)]
        exact le_mul_of_one_le_left (zero_le_one.trans (unit j)) (Finset.one_le_prod₀ fun i _ ↦ unit i)
      refine ⟨le_mul_of_one_le_right bp.le (unit j),?_⟩
      calc
        B*R j ≤ B*((E*D)*B^2) := mul_le_mul_of_nonneg_left (single.trans cost) bp.le
        _ = (E*D)*B^3 := by ring
        _ ≤ C*B^3 := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  · have ident : (∏ i ∈ Finset.univ.erase (0:Fin 8),widths i) = ∏ j : Fin 7,B*R j := by
      apply mul_left_cancel₀ (show widths 0 ≠ 0 from (bp.trans_le fmin).ne')
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ 0),Fin.prod_univ_succ]; rfl
    rw [ident,Finset.prod_mul_distrib,Fin.prod_const]
    refine (mul_le_mul_of_nonneg_left saved (pow_nonneg bp.le _)).trans_eq ?_
    rw [add_sub_assoc,Real.rpow_add bp,Real.rpow_natCast]
    ring

end DimensionGrowth.SharpEight
