/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.LinearQuotientCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import Mathlib.Algebra.MvPolynomial.Funext

/-! The common side in the rank-two vertex model of the count for cones over cubic fivefolds is the
smallest actual quotient width. It can exceed the original height B. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem sevenWidthVolume (V H : ℝ) (w : Vec ℝ 7) (v : ℝ) (hV : 0 < V) (hH : 0 < H) :
    (V*H^v)^5*(∏ i, (V*H^(w i))/(V*H^v)) = V^5*H^((∑ i, w i)-2*v) := by
  have side (i) : (V*H^(w i))/(V*H^v) = H^(w i-v) := by
    rw [Real.rpow_sub hH]
    field_simp
  simp_rw [side]
  rw [← Real.rpow_sum_of_pos hH,mul_pow,← Real.rpow_natCast (H^v) 5,← Real.rpow_mul hH.le,
    mul_assoc,← Real.rpow_add hH,Finset.sum_sub_distrib]
  congr 2
  simp
  ring

def fivefoldRectangularFamily {K : Type} [Field K] [NumberField K] (A : ℝ) : Family K 9 :=
  fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧
    ∃ (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7) (p : Fin 7),
      Function.Surjective L ∧ (∀ x, eval x F = eval (L x) G) ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      B ≤ relMinimum (LinearMap.ker L) 1 ∧
      (∀ R ≥ (1:ℝ), L '' integralBox K 9 R ⊆ rectBox (fun i ↦ A*R*(A*coeffHeight F)^(w i))) ∧
      (∀ i, w p ≤ w i) ∧ (∑ i, w i)-2*w p ≤ 13/5

/-- The fivefold estimate in every coordinate system gives a rectangular
quotient count. Both long vertex directions remain bounded in the original
fibres. All constants precede the equation, weights, and quotient map. -/
theorem fivefoldRankTwo_rectangularCount (rect : Claim.rectangularCone) (five : Claim.cubicFivefolds)
    (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 < A) :
    withEpsilon K 9 (fivefoldRectangularFamily A) := by
  classical
  intro η hη
  let idCoord := LinearEquiv.refl K (Vec K 9)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨D,hD,cap⟩ := constant_times_power_bound (A*M*A) 2
  have allSeven : withEpsilon K 7 (fun _ _ ↦ True) := fun δ hδ ↦
    cubicEstimate_of_variety (d := 5) (five K 6 δ hδ)
  obtain ⟨C,hC,count⟩ := quotientCone_rectangularCountAt rect K 7 (by decide) (fun _ ↦ True)
    (allSeven.monoFamily fun _ _ _ _ ↦ trivial) D η (zero_lt_one.trans_le hD) hη
  obtain ⟨U,hU,fibres⟩ := longVertexFibreBounds lattice K 9
  have ap := zero_lt_one.trans hA
  have mp := zero_lt_one.trans_le hM
  let c := C*(A*M)^5*A^(13/5:ℝ)*(U*M^2)
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  rintro F geo B hb ⟨low,G,w,L,p,sur,values,weights,long,box,least,budget⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let H := A*coeffHeight F
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA.le (Height.one_le_mulHeight _)
  have hp := zero_lt_one.trans_le ho
  let V := A*(M*B)
  let T (i : Fin 7) := V*H^(w i)
  let R := T p
  have vo : 1 ≤ V := one_le_mul_of_one_le_of_one_le hA.le (one_le_mul_of_one_le_of_one_le hM bo)
  have vp := zero_lt_one.trans_le vo
  have ro : 1 ≤ R := one_le_mul_of_one_le_of_one_le vo (Real.one_le_rpow ho (weights p).1)
  have upper : coeffHeight F ≤ B := low.trans ((Real.rpow_le_rpow_of_exponent_le bo
    (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
  have sides (i) : R ≤ T i ∧ T i ≤ B^D := by
    refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ho (least i)) vp.le,?_⟩
    calc
      _ ≤ V*H := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ho (weights i).2).trans_eq
        (Real.rpow_one _)) vp.le
      _ ≤ V*(A*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper ap.le) vp.le
      _ = (A*M*A)*B^(2:ℝ) := by norm_num [V]; ring
      _ ≤ _ := cap B hb
  have source := box (M*B) (one_le_mul_of_one_le_of_one_le hM bo)
  let I := (LinearEquiv.refl K (Vec K 7)) '' {x | eval x G = 0} ∩ rectBox T
  have images (x) (hx : x ∈ zeroBox F (M*B)) : L x ∈ I := by
    exact ⟨⟨L x,(values x).symm.trans hx.2,rfl⟩,source ⟨x,hx.1,rfl⟩⟩
  have quotient := count G (surjectiveQuotient_geoForm L sur geo values) trivial
    (LinearEquiv.refl K (Vec K 7)) T R B hb ro sides
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have raw := linearImageBox_by_fibres L sur (S := zeroBox F (M*B)) (I := I) (fun _ hx ↦ hx.1) images quotient
    (by positivity : 0 ≤ U*M^2) (fun z ↦ by
      simpa using fibres _ 0 2 (by omega) z M B hM bo long)
  have volume : R^5 * (∏ i, T i/R) = V^5*H^((∑ i, w i)-2*w p) := sevenWidthVolume V H w _ vp hp
  have cost : H^((∑ i, w i)-2*w p) ≤ A^(13/5:ℝ)*B^2 := calc
    _ ≤ H^(13/5:ℝ) := Real.rpow_le_rpow_of_exponent_le ho budget
    _ = A^(13/5:ℝ)*(coeffHeight F)^(13/5:ℝ) := Real.mul_rpow ap.le (Height.mulHeight_pos _).le
    _ ≤ A^(13/5:ℝ)*(B^(19/25:ℝ))^(13/5:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Height.mulHeight_pos _).le low (by norm_num)) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul bp.le,← Real.rpow_natCast B 2]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by norm_num)) (by positivity)
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F geo.1 B bo
  rw [idForm] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (raw.2.trans ?_)⟩
  norm_num only [Nat.cast_ofNat,show (7:ℝ)-2 = 5 by norm_num,Real.rpow_ofNat,show (9:ℝ)-2 = 7 by norm_num]
  rw [mul_assoc (C*B^η),volume]
  calc
    _ ≤ (C*B^η*(V^5*(A^(13/5:ℝ)*B^2)))*(U*M^2) := by gcongr
    _ = c*B^(7+η) := by rw [Real.rpow_add bp,Real.rpow_ofNat]; dsimp [V,c]; ring

end DimensionGrowth
