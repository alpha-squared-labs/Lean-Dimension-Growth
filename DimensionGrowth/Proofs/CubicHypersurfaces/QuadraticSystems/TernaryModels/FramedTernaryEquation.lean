/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.AffineChartGridHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Clearing the inverse of a number-field frame in a ternary cubic.
Cramer's rule uses the same determinant for every grid evaluation. -/

public noncomputable section
open Module Matrix NumberField MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

theorem translatedFrame_entryWidth (T : Vec K 3 ≃ₗ[K] Vec K 3) (v : Vec K 3)
    (W : Vec ℝ 3) {B : ℝ} (hB : 1 ≤ B) (hW : ∀ i, 1 ≤ W i)
    (bounds : ∀ x ∈ integralBox K 3 B, ∀ i, integralWidth (T (x-v) i) (W i)) (i j : Fin 3) :
    integralWidth (T.toLinearMap.toMatrix' i j) ((2:ℝ)^finrank ℚ K * W i) := by
  let e : Vec K 3 := Pi.single j 1
  have zero : (0 : Vec K 3) ∈ integralBox K 3 B := by
    simp [integralBox,isIntegral_zero,zero_pow (finrank_pos (R := ℚ) (M := K)).ne',zero_le_one.trans hB]
  have unit : e ∈ integralBox K 3 B := by
    constructor
    · intro t
      by_cases eq : t = j <;> simp [e,eq,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
    · intro t w
      by_cases eq : t = j <;>
        simp [e,eq,Pi.single_eq_of_ne,hB,zero_pow (finrank_pos (R := ℚ) (M := K)).ne',zero_le_one.trans hB]
  have hu := houseBound_of_relativeWidth (zero_le_one.trans (hW i)) (bounds e unit i)
  have hz := houseBound_of_relativeWidth (zero_le_one.trans (hW i)) (bounds 0 zero i)
  have diff : T (e-v) i - T (0-v) i = T.toLinearMap.toMatrix' i j := by
    calc
      _ = T.toLinearMap ((e-v)-(0-v)) i := (congrFun (T.toLinearMap.map_sub _ _) i).symm
      _ = _ := by rw [show (e-v)-(0-v) = e by abel]; rfl
  have h := (hu.sub hz).relativeWidth
  rw [diff,← two_mul,mul_pow,Real.rpow_inv_natCast_pow (zero_le_one.trans (hW i)) finrank_pos.ne'] at h
  exact h

private theorem ternaryCubic_valueWidth {G : Poly K 3} (hom : G.IsHomogeneous 3) {H V : ℝ}
    (hH : 0 ≤ H) (hV : 0 ≤ V) (coeff : largeCoefficients G H) (z : Vec K 3)
    (hz : ∀ i, integralWidth (z i) V) :
    integralWidth (eval z G) ((10:ℝ)^finrank ℚ K * H * V^3) := by
  let root (t : ℝ) := t^((finrank ℚ K:ℝ)⁻¹)
  have h := (homogeneousEval_house hom (Real.rpow_nonneg hH _)
    (pow_nonneg (Real.rpow_nonneg hV _) 3) (fun m hm ↦ houseBound_of_relativeWidth hH (coeff m hm))
    z (fun i ↦ houseBound_of_relativeWidth hV (hz i))).relativeWidth
  change integralWidth _ (((10:ℝ)*root H*root V^3)^finrank ℚ K) at h
  rw [mul_pow,mul_pow,pow_right_comm (root V)] at h
  simpa only [root,Real.rpow_inv_natCast_pow hH (finrank_pos (R := ℚ) (M := K)).ne',
    Real.rpow_inv_natCast_pow hV (finrank_pos (R := ℚ) (M := K)).ne'] using h

/-- Coefficient height of the actual ternary equation in the inverse
frame. A common determinant cubed clears every sample on the grid. -/
theorem inverseFrame_cubicHeight (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ (T : Vec K 3 ≃ₗ[K] Vec K 3) (G : Poly K 3) {H U : ℝ},
      G.IsHomogeneous 3 → 1 ≤ H → (3:ℝ)^finrank ℚ K ≤ U → largeCoefficients G H →
      (∀ i j, integralWidth (T.toLinearMap.toMatrix' i j) U) →
      coeffHeight (linearPullback T.symm.toLinearMap G) ≤ C * H * U^9 := by
  classical
  let r := finrank ℚ K
  obtain ⟨c,hc,recover⟩ := affineChartGrid_height K 2 3
  let f := (6:ℝ)^r
  let D := (10:ℝ)^r
  let C := c*D*f^3
  have hf : 1 ≤ f := one_le_pow₀ (by norm_num)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  refine ⟨C,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hD) (one_le_pow₀ hf),?_⟩
  intro T G H U hom hH cap size entry
  let A := T.toLinearMap.toMatrix'
  let V := f*U^3
  have hU : 1 ≤ U := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans cap
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hU)
  have regular : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y h
    exact T.injective (by simpa only [A,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using h))
  have det : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp regular).ne_zero
  let F := linearPullback T.symm.toLinearMap G
  let y (p : Fin 2 → Fin 4) := eval (affineChartGridPoint K p) F
  have sample (p : Fin 2 → Fin 4) : integralWidth (A.det^3*y p) (D*H*V^3) := by
    let u := affineChartGridPoint K p
    have grid (i : Fin 3) : integralWidth (u i) U := by
      have small (a : ℕ) (ha : a ≤ 3) : integralWidth (a:K) U := by
        exact ⟨isIntegral_natCast a,fun w ↦ by
          rw [w.map_natCast]
          exact (pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast ha : (a:ℝ) ≤ 3) r).trans cap⟩
      cases i using Fin.lastCases with
      | last =>
        rw [show u (Fin.last 2) = 1 from Fin.snoc_last ..]
        simpa using small 1 (by decide)
      | cast i => simpa [u,affineChartGridPoint] using small (p i).val (by omega)
    have lift (i : Fin 3) : integralWidth (A.cramer u i) V := by
      rw [Matrix.cramer_apply]
      have bnd := integralDet_width (A.updateCol i u) U (zero_le_one.trans hU) (by
        intro j t
        by_cases eq : t = i
        · subst t; simpa using grid j
        · simpa only [Matrix.updateCol_ne eq] using entry j t)
      simpa only [Fintype.card_fin,show Nat.factorial 3 = 6 from rfl,Nat.cast_ofNat] using bnd
    have back : A.cramer u = A.det • T.symm u := by
      apply T.injective
      rw [T.map_smul,T.apply_symm_apply]
      exact (T.toLinearMap.toMatrix'_mulVec _).symm.trans (Matrix.mulVec_cramer A u)
    have h := ternaryCubic_valueWidth hom (zero_le_one.trans hH) (zero_le_one.trans hV) size _ lift
    simpa only [back,hom.eval_smul,y,F,eval_linearPullback,LinearEquiv.coe_toLinearMap,u,D] using h
  have h := height_of_integralWidth (fun p ↦ A.det^3*y p)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD hH) (one_le_pow₀ hV)) sample
  change Height.mulHeight (A.det^3 • y) ≤ _ at h
  rw [Height.mulHeight_smul_eq_mulHeight _ (pow_ne_zero _ det)] at h
  calc
    _ ≤ c*Height.mulHeight y := recover F (homogeneous_linearPullback _ hom)
    _ ≤ c*(D*H*V^3) := mul_le_mul_of_nonneg_left h (zero_le_one.trans hc)
    _ = C*H*U^9 := by dsimp only [V,C]; ring

/-- Any common translated-point frame of volume at most C₀ B⁴ gives a
single integral ternary equation of polynomial coefficient width in that
frame. The exponent is fixed before the frame and the cubic. -/
theorem translatedFrame_integralEquation (K : Type) [Field K] [NumberField K]
    (A C₀ : ℝ) (hA : 1 ≤ A) (hC₀ : 1 ≤ C₀) :
    ∃ E ≥ (1:ℝ), ∀ (T : Vec K 3 ≃ₗ[K] Vec K 3) (v : Vec K 3) (W : Vec ℝ 3) (G : Poly K 3) (B : ℝ),
      2 ≤ B → G.IsHomogeneous 3 → largeCoefficients G (B^A) → (∀ i, 1 ≤ W i) →
      (∏ i, W i) ≤ C₀*B^4 → (∀ x ∈ integralBox K 3 B, ∀ i, integralWidth (T (x-v) i) (W i)) →
      ∃ (F : Poly (𝓞 K) 3) (s : K), s ≠ 0 ∧
        MvPolynomial.map (algebraMap (𝓞 K) K) F = s • linearPullback T.symm.toLinearMap G ∧
        ∀ m, integralWidth (F.coeff m : K) (B^E) := by
  classical
  obtain ⟨c,hc,height⟩ := inverseFrame_cubicHeight K
  obtain ⟨b,hb,balance⟩ := cubicFrame_balanceCoefficients K
  let r := finrank ℚ K
  let u := (3:ℝ)^r*C₀
  obtain ⟨E,hE,power⟩ := constant_times_power_bound (b*c*u^9) (A+36)
  refine ⟨E,hE,?_⟩
  intro T v W G B hB hom size unit vol coords
  have hB₁ : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le hB₁
  let U := u*B^4
  have cap : (3:ℝ)^r ≤ U := by
    change _ ≤ (3:ℝ)^r*C₀*B^4
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hB₁))
  have fits (i j : Fin 3) : integralWidth (T.toLinearMap.toMatrix' i j) U := by
    have cut : W i ≤ ∏ t, W t := by
      rw [← Finset.prod_erase_mul _ W (Finset.mem_univ i)]
      exact le_mul_of_one_le_left (zero_le_one.trans (unit i)) (Finset.one_le_prod₀ fun h _ ↦ unit h)
    have h := translatedFrame_entryWidth T v W hB₁ unit coords i j
    have le : (2:ℝ)^r*W i ≤ U := calc
      _ ≤ (3:ℝ)^r*(C₀*B^4) := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) r)
        (cut.trans vol) (zero_le_one.trans (unit i)) (by positivity)
      _ = U := by dsimp only [U,u]; ring
    exact ⟨h.1,fun w ↦ (h.2 w).trans le⟩
  let P := linearPullback T.symm.toLinearMap G
  have bound := height T G hom (Real.one_le_rpow hB₁ (zero_le_one.trans hA)) cap size fits
  obtain ⟨s,coeff⟩ := balance 3 P
  let H := b*coeffHeight P
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hb (Height.one_le_mulHeight _)
  have hp : ((s:K) • P).IsHomogeneous 3 := by
    simpa only [smul_eq_C_mul] using (homogeneous_linearPullback T.symm.toLinearMap hom).C_mul (s:K)
  obtain ⟨F,eq,_,_⟩ := integralFormModel _ hp hH coeff
  have le : H ≤ B^E := calc
    _ ≤ b*(c*B^A*U^9) := mul_le_mul_of_nonneg_left bound (zero_le_one.trans hb)
    _ = (b*c*u^9)*B^(A+36) := by
      rw [Real.rpow_add pos,show B^(36:ℝ) = B^36 from Real.rpow_ofNat ..]
      dsimp only [U]
      ring
    _ ≤ _ := power B hB
  refine ⟨F,s,s.ne_zero,eq,fun m ↦ ?_⟩
  have eqm : (F.coeff m : K) = ((s:K) • P).coeff m := by rw [←eq,coeff_map]
  rw [eqm]
  by_cases mem : m ∈ ((s:K) • P).support
  · exact ⟨(coeff m mem).1,fun w ↦ ((coeff m mem).2 w).trans le⟩
  · rw [MvPolynomial.notMem_support_iff.mp mem]
    exact ⟨isIntegral_zero,fun w ↦ by rw [map_zero,zero_pow finrank_pos.ne']; positivity⟩

end DimensionGrowth
