/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.AffineBinaryConic
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldQuotientBox
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinaryCount
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FivefoldBinaryCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

theorem regularBinary (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 < A) :
    sharp K 9 (fivefoldRegularBinaryFamily A) := by
  let η : ℝ := 1/10
  have hη : 0 < η := by norm_num [η]
  let idCoord := LinearEquiv.refl K (Vec K 9)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨J,hJ,cap⟩ := constant_times_power_bound (A*M*A) 2
  obtain ⟨C,hC,openCount⟩ := regularBinaryChart_openCount K J η hJ hη
  obtain ⟨N,hN,cut⟩ := quotientIntersectionBox_degree boxes K 9 21 (by decide)
  obtain ⟨U,hU,fibre⟩ := longVertexFibreBounds lattice K 9
  have ap := zero_lt_one.trans hA
  have mp := zero_lt_one.trans_le hM
  let c := C*((A*M)^5*A^(5/2:ℝ))*(U*M^2)
  have cp : 0 < c := by dsimp [c]; positivity
  refine ⟨N*M^7+c,by positivity,?_⟩
  rintro F geo B hb ⟨low,G,w,L,sur,values,weights,long,frame,chart⟩
  obtain ⟨E,q,dE,proper,regular⟩ := chart
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let H := A*coeffHeight F
  let V := A*(M*B)
  let T (i : Fin 7) := V*H^(w i)
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA.le (Height.one_le_mulHeight _)
  have vo : 1 ≤ V := one_le_mul_of_one_le_of_one_le hA.le (one_le_mul_of_one_le_of_one_le hM bo)
  have vp := zero_lt_one.trans_le vo
  have upper : coeffHeight F ≤ B := low.trans ((Real.rpow_le_rpow_of_exponent_le bo
    (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
  have sides (i) : 1 ≤ T i ∧ T i ≤ B^J := by
    refine ⟨one_le_mul_of_one_le_of_one_le vo (Real.one_le_rpow ho (weights i).1),?_⟩
    calc
      _ ≤ V*H := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ho
        ((weights i).2.trans (by norm_num))).trans_eq (Real.rpow_one H)) vp.le
      _ ≤ V*(A*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper ap.le) vp.le
      _ = (A*M*A)*B^(2:ℝ) := by norm_num [V]; ring
      _ ≤ _ := cap B hb
  let σ := Tuple.sort w
  have volume : (∏ i : Fin 5, T (σ (i.castAdd 2))) ≤ ((A*M)^5*A^(5/2:ℝ))*B^(69/10:ℝ) := calc
    _ ≤ ∏ _ : Fin 5, V*H^(1/2:ℝ) := Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (sides _).1)
      (fun i _ ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ho (weights _).2) vp.le)
    _ = V^5*(A^(5/2:ℝ)*(coeffHeight F)^(5/2:ℝ)) := by
      rw [Fin.prod_const,mul_pow,← Real.rpow_natCast (H^(1/2:ℝ)) 5,← Real.rpow_mul (zero_le_one.trans ho)]
      change V^5*H^((1/2:ℝ)*5) = _
      rw [show (1/2:ℝ)*5 = 5/2 by norm_num,show H = A*coeffHeight F from rfl,
        Real.mul_rpow ap.le (show 0 ≤ coeffHeight F from (Height.mulHeight_pos _).le)]
    _ ≤ V^5*(A^(5/2:ℝ)*B^(19/10:ℝ)) := by
      gcongr
      calc
        _ ≤ (B^(19/25:ℝ))^(5/2:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le low (by norm_num)
        _ = B^((19/25:ℝ)*(5/2)) := (Real.rpow_mul bp.le ..).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    _ = _ := by rw [show (69/10:ℝ) = 5+19/10 by norm_num,Real.rpow_add bp,Real.rpow_ofNat]; dsimp [V]; ring
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have unit := one_le_mul_of_one_le_of_one_le hM bo
  have closed := cut 7 L F G E sur values geo dE proper (M*B) unit
  have opened := openCount G E σ q T B hb sides regular
  have raw := quotientBox_by_fibres F G E L sur values (frame (M*B) unit) closed opened
    (by positivity : 0 ≤ U*M^2) (fun z ↦ by simpa using fibre _ 0 2 (by omega) z M B hM bo long)
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F geo.1 B bo
  rw [idForm] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (raw.2.trans ?_)⟩
  norm_num only [add_zero,Nat.cast_ofNat,show (9:ℝ)-2 = 7 by norm_num,Real.rpow_ofNat]
  rw [add_mul]
  apply add_le_add
  · rw [mul_pow,mul_assoc]
  · calc
      _ ≤ (C*B^η*(((A*M)^5*A^(5/2:ℝ))*B^(69/10:ℝ)))*(U*M^2) := by gcongr
      _ = c*(B^η*B^(69/10:ℝ)) := by dsimp [c]; ring
      _ = c*B^7 := by rw [←Real.rpow_add bp,show η+69/10 = 7 by norm_num [η],Real.rpow_ofNat]

end DimensionGrowth.SharpHeavy
