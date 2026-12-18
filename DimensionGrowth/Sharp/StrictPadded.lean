/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLinear
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.RectangularCone
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.CubicQuotientRectangle
public import DimensionGrowth.Sharp.StableVertex
public import DimensionGrowth.Sharp.RankCases
import Mathlib.Tactic

/-! Exact endpoint. Adapted from CubicQuotientRectangle. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpEight
open SharpHeavy

private theorem quotientWidthVolume (d : ℕ) (V H : ℝ) (w : Vec ℝ (d+2)) (v : ℝ) (hV : 0 < V) (hH : 0 < H) :
    (V*H^v)^d * (∏ i, (V*H^(w i))/(V*H^v)) = V^d * H^((∑ i, w i)-2*v) := by
  have side (i) : (V*H^(w i))/(V*H^v) = H^(w i-v) := by
    rw [Real.rpow_sub hH]
    field_simp
  simp_rw [side]
  rw [← Real.rpow_sum_of_pos hH,mul_pow,← Real.rpow_natCast (H^v) d,← Real.rpow_mul hH.le,
    mul_assoc,← Real.rpow_add hH,Finset.sum_sub_distrib]
  congr 2
  simp
  ring

/-- For an original cubic with a short-free vertex of dimension `n-(d+2)`,
count its image on a `d`-dimensional cubic at the enlarged common width.
The number-field and coefficient-height constants are uniform in the frame. -/
theorem paddedRectangle (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n d : ℕ) (hd : 2 ≤ d) (hn : d+2 < n)
    (base : SharpFamily.estimate K (d+2) (fun _ _ ↦ True)) {A s : ℝ}
    (hA : 1 ≤ A) (hs : 0 ≤ s) (cost : (19/25:ℝ)*s ≤ (n-(d+2):ℕ)) :
    sharp K n (fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧
      ∃ (G : Poly K (d+2)) (w : Vec ℝ (d+2)) (v : ℝ), quotientFrame F A G w ∧
        0 ≤ v ∧ v ≤ 1 ∧ (∑ i, max (w i) v)-2*v ≤ s) := by
  classical
  let t := n-(d+2)
  have nt : n = t+(d+2) := by dsimp [t]; omega
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨q,hq,sq⟩ := SharpFamily.squareEstimate K (d+2) _ (by intro n m F G L s g e h; trivial) (by omega) base
  obtain ⟨C,hC,count⟩ := sharpRectangleFactors K (d+2) (by omega) q hq
  obtain ⟨U,hU,fibres⟩ := longVertexFibreBounds lattice K n
  have ap := zero_lt_one.trans_le hA
  have mp := zero_lt_one.trans_le hM
  let c := C*(A*M)^d*A^s*(U*M^t)
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  rintro F geo B hb ⟨low,free,G,w,v,⟨L,sur,values,weights,_,box⟩,v0,v1,budget⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let H := A*coeffHeight F
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  have hp := zero_lt_one.trans_le ho
  let V := A*(M*B)
  let w' (i : Fin (d+2)) := max (w i) v
  let T (i : Fin (d+2)) := V*H^(w' i)
  let R := V*H^v
  have vo : 1 ≤ V := one_le_mul_of_one_le_of_one_le hA (one_le_mul_of_one_le_of_one_le hM bo)
  have vp := zero_lt_one.trans_le vo
  have ro : 1 ≤ R := one_le_mul_of_one_le_of_one_le vo (Real.one_le_rpow ho v0)
  have sides (i) : R ≤ T i :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ho (le_max_right ..)) vp.le
  have source := box (M*B) (one_le_mul_of_one_le_of_one_le hM bo)
  let I := (LinearEquiv.refl K (Vec K (d+2))) '' {x | eval x G = 0} ∩ rectBox T
  have images (x) (hx : x ∈ zeroBox F (M*B)) : L x ∈ I := by
    refine ⟨⟨L x,(values x).symm.trans hx.2,rfl⟩,fun i ↦ ?_⟩
    have side := source ⟨x,hx.1,rfl⟩ i
    exact ⟨side.1,fun u ↦ (side.2 u).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ho (le_max_left (w i) v)) vp.le)⟩
  have rp := zero_lt_one.trans_le ro
  have quotient := count _ (sq G (surjectiveQuotient_geoForm L sur geo values) trivial)
    (LinearEquiv.refl K (Vec K (d+2))) (fun i ↦ T i/R) R ro (fun i ↦ (one_le_div rp).mpr (sides i))
  simp only [div_mul_cancel₀ _ rp.ne',Nat.add_sub_cancel] at quotient
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have rank : finrank K (LinearMap.ker L) = t := by omega
  have long := quotientKernel_firstMinimum_of_shortFree L values (by omega) free hA bp.le
  have raw := linearImageBox_by_fibres L sur (S := zeroBox F (M*B)) (I := I) (fun _ hx ↦ hx.1) images quotient
    (by positivity : 0 ≤ U*M^t) (fun z ↦ by simpa using fibres _ 0 t (by simpa using rank) z M B hM bo long)
  have volume : R^d * (∏ i, T i/R) = V^d*H^((∑ i, w' i)-2*v) := quotientWidthVolume d V H w' v vp hp
  have powerBound : H^((∑ i, w' i)-2*v) ≤ A^s*B^t := calc
    _ ≤ H^s := Real.rpow_le_rpow_of_exponent_le ho budget
    _ = A^s*(coeffHeight F)^s := Real.mul_rpow ap.le (Height.mulHeight_pos _).le
    _ ≤ A^s*(B^(19/25:ℝ))^s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Height.mulHeight_pos _).le low hs) (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_mul bp.le,← Real.rpow_natCast B t]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo cost) (by positivity)
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F geo.1 B bo
  rw [idForm] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (raw.2.trans ?_)⟩
  rw [add_zero,mul_assoc C,volume]
  calc
    _ ≤ (C*(V^d*(A^s*B^t)))*(U*M^t) := by gcongr
    _ = c*(B^d*B^t) := by dsimp [V,c]; ring
    _ = _ := by
      rw [← Real.rpow_natCast B d,← Real.rpow_natCast B t,← Real.rpow_add bp]
      congr 2
      rw [nt]
      push_cast
      ring

end DimensionGrowth.SharpEight
