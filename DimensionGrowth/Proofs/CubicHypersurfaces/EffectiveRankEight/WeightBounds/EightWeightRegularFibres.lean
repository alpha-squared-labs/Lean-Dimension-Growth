/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightBinaryReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinaryCritical
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import Mathlib.Algebra.MvPolynomial.Funext

/-! Nondegenerate binary fibres on the eight-variable quotient. The
six parameter widths are multiplied before lifting the quotient count
to the ten-dimensional original box. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def eightWeightRegularBinary {K : Type} [Field K] [NumberField K] (A : ℝ) : Family K 10 :=
  fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8),
    quotientFrame F A G w ∧ eightWeightBinaryBlock G w ∧ regularBinaryChart G (Tuple.sort w)

/-- For a regular quadratic fibre, the open conic contributes O(B^η).
Its discriminant and critical numerator give a single proper exceptional
intersection in the original coordinates. -/
theorem eightWeight_regularBinaryCount_of_parameterBudget (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] {A : ℝ} (hA : 1 ≤ A) :
    withEpsilon K 10 (fun F B ↦ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8),
      quotientFrame F A G w ∧ (∑ i : Fin 6,w (Tuple.sort w (i.castAdd 2)))≤7/3 ∧ regularBinaryChart G (Tuple.sort w)) := by
  intro η hη
  let idCoord := LinearEquiv.refl K (Vec K 10)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨J,hJ,cap⟩ := constant_times_power_bound (A*M*A) 2
  obtain ⟨C,hC,openCount⟩ := regularBinaryChart_openCount (m := 6) K J η hJ hη
  obtain ⟨N,hN,cut⟩ := quotientIntersectionBox_degree boxes K 10 21 (by decide)
  obtain ⟨U,hU,fibre⟩ := longVertexFibreBounds lattice K 10
  have ap := zero_lt_one.trans_le hA
  have mp := zero_lt_one.trans_le hM
  let c := C*((A*M)^6*A^(7/3:ℝ))*(U*M^2)
  have cp : 0 < c := by dsimp [c]; positivity
  refine ⟨N*M^8+c,by positivity,?_⟩
  rintro F geo B hb ⟨low,free,G,w,⟨L,sur,values,weights,_,frame⟩,budget,E,q,dE,proper,regular⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let H := A*coeffHeight F
  let V := A*(M*B)
  let T (i : Fin 8) := V*H^(w i)
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  have vo : 1 ≤ V := one_le_mul_of_one_le_of_one_le hA (one_le_mul_of_one_le_of_one_le hM bo)
  have vp := zero_lt_one.trans_le vo
  have upper : coeffHeight F ≤ B := low.trans ((Real.rpow_le_rpow_of_exponent_le bo
    (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
  have sides (i) : 1 ≤ T i ∧ T i ≤ B^J := by
    refine ⟨one_le_mul_of_one_le_of_one_le vo (Real.one_le_rpow ho (weights.1 i).1),?_⟩
    calc
      _ ≤ V*H := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ho (weights.1 i).2).trans_eq
        (Real.rpow_one _)) vp.le
      _ ≤ V*(A*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper ap.le) vp.le
      _ = (A*M*A)*B^(2:ℝ) := by norm_num [V]; ring
      _ ≤ _ := cap B hb
  let σ := Tuple.sort w
  let P := ∑ i : Fin 6, w (σ (i.castAdd 2))
  change P≤7/3 at budget
  have volume : (∏ i : Fin 6, T (σ (i.castAdd 2))) ≤ ((A*M)^6*A^(7/3:ℝ))*B^8 := calc
    _ = V^6*H^P := by simp only [T,P,Finset.prod_mul_distrib,Fin.prod_const,Real.rpow_sum_of_pos (zero_lt_one.trans_le ho)]
    _ ≤ V^6*H^(7/3:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ho budget) (pow_nonneg vp.le _)
    _ ≤ V^6*(A^(7/3:ℝ)*B^2) := by
      rw [show H = A*coeffHeight F from rfl,Real.mul_rpow ap.le (show 0 ≤ coeffHeight F from (Height.mulHeight_pos _).le)]
      gcongr
      calc
        _ ≤ (B^(19/25:ℝ))^(7/3:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le low (by norm_num)
        _ = B^((19/25:ℝ)*(7/3)) := (Real.rpow_mul bp.le ..).symm
        _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ)*(7/3) ≤ 2)).trans_eq (Real.rpow_ofNat ..)
    _ = _ := by dsimp [V]; ring
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have long := quotientKernel_firstMinimum_of_shortFree L values (by omega) free hA bp.le
  have unit := one_le_mul_of_one_le_of_one_le hM bo
  have closed := cut 8 L F G E sur values geo dE proper (M*B) unit
  have opened := openCount G E σ q T B hb sides regular
  have raw := quotientBox_by_fibres F G E L sur values (frame (M*B) unit) closed opened
    (by positivity : 0 ≤ U*M^2) (fun z ↦ by simpa using fibre _ 0 2 (by omega) z M B hM bo long)
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F geo.1 B bo
  rw [idForm] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (raw.2.trans ?_)⟩
  norm_num only [Nat.cast_ofNat,show (10:ℝ)-2 = 8 by norm_num,Real.rpow_ofNat]
  rw [add_mul]
  apply add_le_add
  · rw [mul_pow,← mul_assoc,← Real.rpow_natCast B 8]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by push_cast; linarith)) (by positivity)
  · calc
      _ ≤ (C*B^η*(((A*M)^6*A^(7/3:ℝ))*B^8))*(U*M^2) := by gcongr
      _ = c*B^(8+η) := by rw [Real.rpow_add bp,Real.rpow_ofNat]; dsimp [c]; ring

theorem eightWeight_regularBinaryCount (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] {A : ℝ} (hA : 1 ≤ A) :
    withEpsilon K 10 (eightWeightRegularBinary A) := by
  apply (eightWeight_regularBinaryCount_of_parameterBudget boxes lattice K hA).monoFamily
  rintro F B _ ⟨coeff,free,G,w,frame,block,chart⟩
  let σ := Tuple.sort w
  have total : (∑ i,w i)=(∑ i : Fin 6,w (σ (i.castAdd 2)))+(w (σ 6)+w (σ 7)) := by
    rw [←Equiv.sum_comp σ w,Fin.sum_univ_add (a:=6) (b:=2),Fin.sum_univ_two]; rfl
  have bound := block.2.2.2.2.2.2.2.2.1
  change (∑ i,w i)-w (σ 7)-w (σ 6)≤7/3 at bound
  exact ⟨coeff,free,G,w,frame,by linarith only [bound,total],chart⟩

end DimensionGrowth
