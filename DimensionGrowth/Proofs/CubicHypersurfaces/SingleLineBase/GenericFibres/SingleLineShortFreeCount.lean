/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSharpBox
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagIntegralModel
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels

/-! On the low-coefficient range the actual nonzero differences avoid the
reduced vertex. This pays for the diagonal in the original dimension
even with only four or five independent quadratic outputs. -/
public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Balance a low-coefficient form and its projective representatives in
one original box. The short-vertex radius is chosen before the form and height. -/
theorem shortFreeSharp_of_integralBoxes (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n)
    (family : Poly K n → Prop) (scale : ∀ {F : Poly K n} {a : K},geoForm 3 F → a≠0 → family F → family (a • F))
    (boxes : ∀ A : ℝ, 1≤A → ∃ c > (0:ℝ), ∃ M ≥ (1:ℝ), ∃ B₀, ∀ B≥B₀, ∀ F : Poly (𝓞 K) n,
      F.IsHomogeneous 3 → (∀ i,integralWidth (F.coeff i:K) (B^(2:ℝ))) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → family g → largeCoefficients g (A*B^(19/25:ℝ)) → shortFree g (M*B) →
        CardBound (zeroBox g B) (c*B^((n:ℝ)-2))) :
    ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ family F ∧ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨m,mo,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨A,ao,normalize⟩ := cubicFrame_balanceCoefficients K
  obtain ⟨c,cp,R,ro,B₀,count⟩ := boxes A ao
  let U := max m (max A B₀)
  let d := (n:ℝ)-2
  have uo : 1≤U := mo.trans (le_max_left ..)
  have up := zero_lt_one.trans_le uo
  refine ⟨R*U,one_le_mul_of_one_le_of_one_le ro uo,c*U^d,mul_pos cp (Real.rpow_pos_of_pos up _),?_⟩
  rintro F geo B two ⟨shape,low,free⟩
  let T := U*B
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have ut : U≤T := le_mul_of_one_le_right up.le one
  have inc : B≤T := le_mul_of_one_le_left bp.le uo
  have time : B₀≤T := ((le_max_right ..).trans (le_max_right ..)).trans ut
  have atT : A≤T := ((le_max_left ..).trans (le_max_right ..)).trans ut
  have tp := bp.trans_le inc
  obtain ⟨u,width⟩ := normalize n F
  let G := (u:K) • F
  have gp : geoForm 3 G := geoForm_scale geo u.ne_zero
  have sg : family G := scale geo u.ne_zero shape
  have sv : vertex G=vertex F := by
    ext x
    change polar ((u:K) • F) x=0 ↔ polar F x=0
    rw [polar_scale]
    simp [u.ne_zero]
  have no : shortFree G (R*T) := by simpa only [shortFree,sv,T,←mul_assoc] using free
  obtain ⟨Q,eq,hom,_⟩ := integralFormModel G gp.1 (one_le_mul_of_one_le_of_one_le ao (Height.one_le_mulHeight _)) width
  have cap := low.trans (Real.rpow_le_rpow bp.le inc (by norm_num : (0:ℝ)≤19/25))
  have size : largeCoefficients G (A*T^(19/25:ℝ)) := fun i hi ↦ ⟨(width i hi).1,
    fun v ↦ ((width i hi).2 v).trans (mul_le_mul_of_nonneg_left cap (zero_le_one.trans ao))⟩
  have polynomial : A*T^(19/25:ℝ) ≤ T^(2:ℝ) := by
    rw [Real.rpow_two,pow_two]
    apply mul_le_mul atT _ (Real.rpow_nonneg tp.le _) tp.le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one.trans inc) (by norm_num : (19/25:ℝ)≤1)
  have all (i) : integralWidth (Q.coeff i:K) (T^(2:ℝ)) := by
    rw [show (Q.coeff i:K)=G.coeff i by rw [←eq,coeff_map]]
    by_cases hi : i∈G.support
    · exact ⟨(size i hi).1,fun v ↦ ((size i hi).2 v).trans polynomial⟩
    rw [notMem_support_iff.mp hi]
    exact ⟨isIntegral_zero,fun v ↦ by simp [finrank_pos.ne',sq_nonneg]⟩
  have bound := count T time Q hom all (eq ▸ gp) (eq ▸ sg) (eq ▸ size) (eq ▸ no)
  have same : zeroBox (map (algebraMap (𝓞 K) K) Q) T=zeroBox F T := by
    rw [eq]
    ext x
    simp [G,zeroBox,smul_eq_C_mul,u.ne_zero]
  rw [same] at bound
  have original := transfer F geo.1 B one
  rw [show linearPullback idCoord.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at original
  have enlarged : zeroBox F (m*B)⊆zeroBox F T := fun x hx ↦
    ⟨⟨hx.1.1,fun i v ↦ (hx.1.2 i v).trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩,hx.2⟩
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (original.trans (Set.ncard_le_ncard enlarged bound.1))).trans
    (bound.2.trans_eq ?_)⟩
  change c*(U*B)^d=c*U^d*B^(d+0)
  rw [add_zero,Real.mul_rpow up.le bp.le,mul_assoc]

/-- In ten or more original coordinates a fifth-scale nonopposite table on
the effective quotient suffices for the full short-free, low-coefficient
projective estimate. All constants precede the equation and the height. -/
theorem singleLine_boundedFibreShortFree (f j : ℕ) (four : 4≤f) (lowDim : j≤1) (rows : SingleLineEffectiveRowsAt f j)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) (room : f+4≤n) :
    ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ singleLineBoundedFibreModel f j F ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  apply shortFreeSharp_of_integralBoxes K n ten _ (fun geo nz shape ↦ geomNormal_cubic_scale geo.1 nz shape)
  intro A ao
  obtain ⟨c,cp,M,mo,B₀,count⟩ := singleLine_boundedFibreIntegralBox f j four lowDim rows K n room 2 A (by norm_num) ao
  exact ⟨c,cp,M,mo,B₀,fun B high F hom width geo shape coeff free ↦
    count B high F hom width geo shape (Or.inr ⟨ten,coeff,free⟩)⟩

theorem singleLine_shortFree_of_nonopposite (f : ℕ) (four : 4≤f) (rows : SingleLineEffectiveNonoppositeRows f)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ten : 10≤n) (room : f+4≤n) :
    ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ singleLineSmallFibreModel f F ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) :=
  singleLine_boundedFibreShortFree f 1 four le_rfl rows K n ten room

end DimensionGrowth
