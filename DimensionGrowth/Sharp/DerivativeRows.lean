/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import Mathlib.Tactic

/-! The coefficients of the first derivatives span the annihilator of
the vertex. Integral rows of relative width O(H_F) bound its height. -/
public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

theorem derivativeRows_vertex {K : Type} [Field K] {n : ℕ} (F : Poly K n) (s : Kˣ) :
    let row (m : Fin n →₀ ℕ) (i : Fin n) := (s:K)*(pderiv i F).coeff m
    (coordinateAnnihilator (Submodule.span K (Set.range row)) : Set (Vec K n)) = vertex F := by
  intro row
  ext x
  have eq (m) : x ⬝ᵥ row m = (s:K) * (∑ i, x i • pderiv i F).coeff m := by
    simp only [row, dotProduct, coeff_sum, AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change x ∈ coordinateAnnihilator _ ↔ ∑ i, x i • pderiv i F = 0
  rw [mem_coordinateAnnihilator]
  constructor
  · intro h
    ext m
    have b := h _ (Submodule.subset_span (Set.mem_range_self m))
    rw [eq, mul_eq_zero] at b
    simpa using b.resolve_left s.ne_zero
  · intro zero y hy
    have van : Submodule.span K (Set.range row) ≤ LinearMap.ker (dotProductEquiv K (Fin n) x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,rfl⟩
      change x ⬝ᵥ row m = 0
      simp [eq,zero]
    exact van hy

theorem derivativeRows_width {K : Type} [Field K] [NumberField K] {n δ : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous δ) (s : Kˣ) (T : ℝ) (hT : 0 ≤ T)
    (size : largeCoefficients ((s:K) • F) T) (m : Fin n →₀ ℕ) :
    (fun i ↦ (s:K)*(pderiv i F).coeff m) ∈ integralBox K n ((δ:ℝ)^finrank ℚ K*T) := by
  have each (i) : integralWidth ((s:K)*(pderiv i F).coeff m) ((δ:ℝ)^finrank ℚ K*T) := by
    by_cases nz : (pderiv i F).coeff m = 0
    · rw [nz,mul_zero]
      exact ⟨isIntegral_zero,fun v ↦ by rw [map_zero,zero_pow finrank_pos.ne']; positivity⟩
    rw [coeff_pderiv] at nz ⊢
    have orig := mem_support_iff.mpr (left_ne_zero_of_mul nz)
    have mult : m i + 1 ≤ δ := by
      simpa using (le_degreeOf_of_mem_support i orig).trans
        ((degreeOf_le_totalDegree F i).trans hom.totalDegree_le)
    have small := size (m+Finsupp.single i 1) (mem_support_iff.mpr (by
      rw [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul]
      exact mul_ne_zero s.ne_zero (mem_support_iff.mp orig)))
    rw [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul] at small
    have factor := (HouseBound.natCast (K:=K) (m i + 1)).mono
      (by exact_mod_cast mult : ((m i + 1 : ℕ):ℝ) ≤ (δ:ℝ))
    have res := ((houseBound_of_relativeWidth hT small).mul factor).relativeWidth
    rw [mul_pow, Real.rpow_inv_natCast_pow hT finrank_pos.ne', mul_comm T] at res
    simpa only [Nat.cast_add,Nat.cast_one,mul_assoc] using res
  exact ⟨fun i ↦ (each i).1,fun i ↦ (each i).2⟩

theorem vertexHeightByDegree (K : Type) [Field K] [NumberField K] (n δ : ℕ) (hd : 1 ≤ δ) :
    ∃ C ≥ (1:ℝ), ∀ F : Poly K n, F.IsHomogeneous δ →
      ∃ U : Submodule K (Vec K n), (U : Set (Vec K n)) = vertex F ∧
        planeHeight U ≤ C*(coeffHeight F)^n := by
  obtain ⟨a,ha,bal⟩ := cubicFrame_balanceCoefficients K
  let k := finrank ℚ K
  let c := (δ:ℝ)^k*a
  let V := (n.factorial:ℝ)^k*2^n
  have unit : 1 ≤ c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hd)) ha
  have vp : 0 < V := by dsimp [V]; positivity
  refine ⟨max 1 (V*c^n),le_max_left ..,?_⟩
  intro F hom
  obtain ⟨s,h⟩ := bal n F
  let row (m : Fin n →₀ ℕ) (i : Fin n) := (s:K)*(pderiv i F).coeff m
  let S := Submodule.span K (Set.range row)
  let T := c * coeffHeight F
  have one : 1 ≤ T := one_le_mul_of_one_le_of_one_le unit (Height.one_le_mulHeight _)
  have short : S ≤ integralBoxSpan S T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    refine Submodule.subset_span ⟨Submodule.subset_span (Set.mem_range_self m),?_⟩
    dsimp only [T,c]
    rw [mul_assoc]
    exact derivativeRows_width F hom s _ (mul_nonneg (zero_le_one.trans ha)
      (Height.mulHeight_pos _).le) h m
  have hr : finrank K S ≤ n := (Submodule.finrank_le S).trans_eq (Module.finrank_fin_fun K)
  have prod : (∏ i : Fin (finrank K S), relMinimum S (i.val+1)) ≤ T^n := calc
    _ ≤ ∏ _i : Fin (finrank K S), T := Finset.prod_le_prod₀
      (fun i _ ↦ zero_le_one.trans (relMinimum_one_le S (by omega) i.isLt)) (fun i _ ↦
        relMinimum_le_of_rank S (zero_le_one.trans one) (i.isLt.trans_le (Submodule.finrank_mono short)))
    _ = T^finrank K S := Fin.prod_const ..
    _ ≤ _ := pow_le_pow_right₀ one hr
  refine ⟨coordinateAnnihilator S,derivativeRows_vertex F s,?_⟩
  rw [coordinateAnnihilator_height]
  calc
    _ ≤ V*T^n := (planeHeight_le_minima S).trans (mul_le_mul_of_nonneg_left prod vp.le)
    _ = V*c^n*(coeffHeight F)^n := by dsimp only [T]; rw [mul_pow]; ring!
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (Height.mulHeight_pos _).le _)

end DimensionGrowth
