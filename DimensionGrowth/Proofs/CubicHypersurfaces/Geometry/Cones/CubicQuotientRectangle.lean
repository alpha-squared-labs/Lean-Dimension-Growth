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

/-! A rectangular count on the effective quotient. Raising the shortest
sides to a common width lets the two smallest weights drop out of the
width budget for a cubic hypersurface. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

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
theorem cubicQuotient_paddedRectangle (rect : Claim.rectangularCone) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n d : ℕ) (hd : 1 ≤ d) (hn : d+2 < n)
    (base : withEpsilon K (d+2) (fun _ _ ↦ True)) {A s : ℝ}
    (hA : 1 ≤ A) (hs : 0 ≤ s) (cost : (19/25:ℝ)*s ≤ (n-(d+2):ℕ)) :
    withEpsilon K n (fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧
      ∃ (G : Poly K (d+2)) (w : Vec ℝ (d+2)) (v : ℝ), quotientFrame F A G w ∧
        0 ≤ v ∧ v ≤ 1 ∧ (∑ i, max (w i) v)-2*v ≤ s) := by
  classical
  let t := n-(d+2)
  have nt : n = t+(d+2) := by dsimp [t]; omega
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  intro η hη
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨D,hD,cap⟩ := constant_times_power_bound (A*M*A) 2
  obtain ⟨C,hC,count⟩ := quotientCone_rectangularCountAt rect K (d+2) (by omega) (fun _ ↦ True)
    (base.monoFamily fun _ _ _ _ ↦ trivial) D η (zero_lt_one.trans_le hD) hη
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
  have upper : coeffHeight F ≤ B := low.trans ((Real.rpow_le_rpow_of_exponent_le bo
    (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
  have sides (i) : R ≤ T i ∧ T i ≤ B^D := by
    refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ho (le_max_right (w i) v)) vp.le,?_⟩
    calc
      _ ≤ V*H := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ho (max_le (weights.1 i).2 v1)).trans_eq
        (Real.rpow_one _)) vp.le
      _ ≤ V*(A*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper ap.le) vp.le
      _ = (A*M*A)*B^(2:ℝ) := by norm_num [V]; ring
      _ ≤ _ := cap B hb
  have source := box (M*B) (one_le_mul_of_one_le_of_one_le hM bo)
  let I := (LinearEquiv.refl K (Vec K (d+2))) '' {x | eval x G = 0} ∩ rectBox T
  have images (x) (hx : x ∈ zeroBox F (M*B)) : L x ∈ I := by
    refine ⟨⟨L x,(values x).symm.trans hx.2,rfl⟩,fun i ↦ ?_⟩
    have side := source ⟨x,hx.1,rfl⟩ i
    exact ⟨side.1,fun u ↦ (side.2 u).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ho (le_max_left (w i) v)) vp.le)⟩
  have quotient := count G (surjectiveQuotient_geoForm L sur geo values) trivial
    (LinearEquiv.refl K (Vec K (d+2))) T R B hb ro sides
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
  have heightExponent : ((d+2:ℕ):ℝ)-2 = d := by push_cast; ring
  rw [heightExponent,Real.rpow_natCast]
  rw [mul_assoc (C*B^η),volume]
  calc
    _ ≤ (C*B^η*(V^d*(A^s*B^t)))*(U*M^t) := by gcongr
    _ = c*(B^d*B^t*B^η) := by dsimp [V,c]; ring
    _ = _ := by
      rw [← Real.rpow_natCast B d,← Real.rpow_natCast B t,← Real.rpow_add bp,← Real.rpow_add bp]
      congr 2
      rw [nt]
      push_cast
      ring

/-- Eleven original coordinates have room for the full sevenfold count
when every side of the effective quotient has weight at most `50/133`. -/
theorem nineQuotient_eleven_smallWeights (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (unit : 1 ≤ A) :
    withEpsilon K 11 (fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧
      ∃ (G : Poly K 9) (w : Vec ℝ 9), quotientFrame F A G w ∧ ∀ i, w i ≤ 50/133) := by
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦
    cubicEstimate_of_variety (d := 7) (seven K 8 ε ep)
  apply (cubicQuotient_paddedRectangle rectangularCone_of_commonWidths latticeMinima K 11 7
    (by decide) (by decide) base (s := 50/19) unit (by norm_num) (by norm_num)).monoFamily
  rintro F B _ ⟨height,free,G,w,frame,small⟩
  refine ⟨height,free,G,w,50/133,frame,by norm_num,by norm_num,?_⟩
  simp_rw [max_eq_right (small _)]
  norm_num

end DimensionGrowth
