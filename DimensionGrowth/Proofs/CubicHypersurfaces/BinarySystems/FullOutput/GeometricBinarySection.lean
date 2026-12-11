/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminantHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminantHeight

/-! Uniform fields of definition for a squarefree binary hyperplane section.
Both bordered determinants and the intermediate polarization are fixed
integral polynomial maps. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

private theorem binaryBorder_integerFamily (ι α β : Type) [Fintype ι] [Fintype α] [Fintype β]
    (A : ι → Fin 3 → α) (M : ι → Fin 3 → Fin 3 → β) :
    ∃ c ≥ (1:ℝ), ∀ (L : Type) [Field L] [NumberField L] (a : α → L) (h : β → L),
      Height.mulHeight (fun t ↦ binaryBorder (a ∘ A t) (Matrix.of fun i j ↦ h (M t i j))) ≤
        c^finrank ℚ L * (Height.mulHeight a * Height.mulHeight h)^2 := by
  let P := borderCoordinatePolynomial ℤ ι α β A M
  have hom (t) : (P t).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun _ _ ↦ IsHomogeneous.sum _ _ _ fun _ _ ↦
      IsHomogeneous.C_mul (IsHomogeneous.sub
        ((isHomogeneous_X ℤ _).mul (isHomogeneous_X ℤ _)) ((isHomogeneous_X ℤ _).mul (isHomogeneous_X ℤ _))) _
  obtain ⟨c,hc,upper⟩ := integerFormFamily_height P hom
  refine ⟨c,hc,?_⟩
  intro L _ _ a h
  let v (t : α × β) := a t.1 * h t.2
  have value (t) : aeval v (P t) = binaryBorder (a ∘ A t) (Matrix.of fun i j ↦ h (M t i j)) := by
    simp only [P,borderCoordinatePolynomial,binaryBorder,map_sum,map_mul,map_sub,aeval_X,v,
      Matrix.det_fin_two,Matrix.submatrix_apply,Matrix.of_apply,Function.comp_apply,map_pow,map_neg,map_one]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← funext value]
  exact (upper L v).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Height.mulHeight_pos _).le (segreHeight_le a h) _) (pow_nonneg (zero_le_one.trans hc) _))

private theorem polarSamples_integerFamily (γ : Type) [Fintype γ] :
    ∃ c ≥ (1:ℝ), ∀ (L : Type) [Field L] [NumberField L] (q : γ × PolarSample → L),
      Height.mulHeight (fun t : γ × Fin 3 × Fin 3 ↦
        q (t.1,.inr t.2) - q (t.1,.inl t.2.1) - q (t.1,.inl t.2.2)) ≤ c^finrank ℚ L * Height.mulHeight q := by
  let P (t : γ × Fin 3 × Fin 3) : MvPolynomial (γ × PolarSample) ℤ :=
    X (t.1,.inr t.2) - X (t.1,.inl t.2.1) - X (t.1,.inl t.2.2)
  have hom t : (P t).IsHomogeneous 1 := ((isHomogeneous_X ℤ _).sub (isHomogeneous_X ℤ _)).sub (isHomogeneous_X ℤ _)
  obtain ⟨c,hc,upper⟩ := integerFormFamily_height P hom
  exact ⟨c,hc,fun L _ _ q ↦ by simpa [P] using upper L q⟩

private theorem columnSample_map {n : ℕ} {L : Type} [Field L] [NumberField L] (d : Fin 3 → Fin n) (t : PolarSample) :
    algebraMap ℚ L ∘ (binaryColumnMap d (polarSampleVector ℚ t)) = binaryColumnMap d (polarSampleVector L t) := by
  let φ := algebraMap ℚ L
  have sample : φ ∘ polarSampleVector ℚ t = polarSampleVector L t := by
    cases t with
    | inl i => exact map_coordinateAxis φ i
    | inr ij =>
      rcases ij with ⟨i,j⟩
      funext l
      change φ ((Pi.single i (1:ℚ) : Vec ℚ 3) l + (Pi.single j (1:ℚ) : Vec ℚ 3) l) =
        (Pi.single i (1:L) : Vec L 3) l + (Pi.single j (1:L) : Vec L 3) l
      exact (map_add φ _ _).trans (congrArg₂ (· + ·) (congrFun (map_coordinateAxis φ i) l) (congrFun (map_coordinateAxis φ j) l))
  funext l
  simp only [Function.comp_apply,binaryColumnMap,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg₂ (· * ·) (congrFun sample i) (congrFun (map_coordinateAxis φ (d i)) l)

/-- Field-uniform degree four in the cubic and degree six in its
hyperplane normal. The same constant base serves all number fields. -/
theorem squarefreeBinary_fieldDiscriminant (n : ℕ) : ∃ c ≥ (1:ℝ), ∀ (L : Type) [Field L] [NumberField L]
    (a : Vec L n) (F : Poly L n), F.IsHomogeneous 3 →
      Height.mulHeight (sectionBorderDiscriminant a F) ≤
        c^finrank ℚ L * Height.mulHeight a^6 * coeffHeight F^4 := by
  classical
  let γ := Fin 3 → Fin n
  let σ := γ × PolarSample
  let μ := σ × Fin 3 × Fin 3
  obtain ⟨D,hD,tests⟩ := rationalHessianSamples_height
    (fun t : μ ↦ binaryColumnMap t.1.1 (polarSampleVector ℚ t.1.2)) (fun t ↦ t.1.1 t.2.1) (fun t ↦ t.1.1 t.2.2)
  obtain ⟨C₁,h₁,inner⟩ := binaryBorder_integerFamily σ (Fin n) μ (fun t ↦ t.1) (fun t i j ↦ (t,i,j))
  obtain ⟨C₂,h₂,pol⟩ := polarSamples_integerFamily γ
  obtain ⟨C₃,h₃,outer⟩ := binaryBorder_integerFamily γ (Fin n) (γ × Fin 3 × Fin 3) id (fun d i j ↦ (d,i,j))
  let C := C₃*(C₂*C₁*D^2)^2
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le h₃ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h₂ h₁) (one_le_pow₀ hD)))
  refine ⟨C,hc,?_⟩
  intro L _ _ a F cubic
  let d := finrank ℚ L
  let t (m : μ) := hessian F (binaryColumnMap m.1.1 (polarSampleVector L m.1.2)) (m.1.1 m.2.1) (m.1.1 m.2.2)
  let q (s : σ) := sectionBorderQuadratic a F s.1 (polarSampleVector L s.2)
  let M (j : γ × Fin 3 × Fin 3) := LinearMap.BilinForm.toMatrix' (sectionBorderQuadratic a F j.1).polarBilin j.2.1 j.2.2
  have ht : Height.mulHeight t ≤ D^d*coeffHeight F := by simpa only [columnSample_map] using tests L F cubic.totalDegree_le
  have hq : Height.mulHeight q ≤ C₁^d*(Height.mulHeight a*Height.mulHeight t)^2 := by
    have eq (s : σ) : q s = binaryBorder (a ∘ s.1) (Matrix.of fun i j ↦ t (s,i,j)) := by
      rw [show q s = _ from binaryBorderQuadratic_apply _ _ _,sectionHessianEntry_apply cubic]; rfl
    rw [funext eq]
    exact inner L a t
  have hm : Height.mulHeight M ≤ C₂^d*Height.mulHeight q := pol L q
  have hs : Height.mulHeight (sectionBorderDiscriminant a F) ≤ C₃^d*(Height.mulHeight a*Height.mulHeight M)^2 := outer L a M
  have combined : Height.mulHeight M ≤ C₂^d*(C₁^d*(Height.mulHeight a*(D^d*coeffHeight F))^2) :=
    hm.trans (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Height.mulHeight_pos _).le (Height.mulHeight_pos _).le)
        (mul_le_mul_of_nonneg_left ht (Height.mulHeight_pos _).le) _) (pow_nonneg (zero_le_one.trans h₁) _)))
      (pow_nonneg (zero_le_one.trans h₂) _))
  calc _ ≤ C₃^d*(Height.mulHeight a*(C₂^d*(C₁^d*(Height.mulHeight a*(D^d*coeffHeight F))^2)))^2 := by
         refine hs.trans ?_; gcongr
       _ = _ := by
         change _ = (C₃*(C₂*C₁*D^2)^2)^d * Height.mulHeight a^6 * coeffHeight F^4
         rw [mul_pow C₃ _ d,pow_right_comm _ 2 d,mul_pow _ (D^2) d,mul_pow C₂ C₁ d,pow_right_comm D 2 d]
         ring

/-- The same base for the relative-height inequality in every L. -/
theorem squarefreeBinary_fieldHeight (n : ℕ) : ∃ c ≥ (1:ℝ), ∀ (L : Type) [Field L] [NumberField L]
    (F : Poly L n) (S H : Submodule L (Vec L n)), F.IsHomogeneous 3 → S ≤ H → finrank L H + 1 = n →
      binarySquarefreeOn F S H → planeHeight S ≤ c^finrank ℚ L * coeffHeight F^(2/3:ℝ) * planeHeight H := by
  classical
  obtain ⟨c,hc,bound⟩ := squarefreeBinary_fieldDiscriminant n
  refine ⟨c,hc,?_⟩
  intro L _ _ F S H cubic sh dim binary
  obtain ⟨a,size,orig⟩ := squarefreeBinary_pluckerDiscriminant cubic sh dim binary
  have ht := bound L a F cubic
  rw [orig] at ht
  have cu : 1 ≤ c^finrank ℚ L := one_le_pow₀ hc
  have hf : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have hh : 0 ≤ planeHeight H := (Height.mulHeight_pos _).le
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0)
    (mul_nonneg (mul_nonneg (zero_le_one.trans cu) (Real.rpow_nonneg hf _)) hh)
  calc _ ≤ c^finrank ℚ L * Height.mulHeight a^6 * coeffHeight F^4 := ht
       _ ≤ (c^finrank ℚ L)^6 * planeHeight H^6 * coeffHeight F^4 := by
         gcongr; exact le_self_pow₀ cu (by decide)
       _ = _ := by
         rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hf]; norm_num; ring

/-- The squarefree step in `Claim.transverseDeterminant` with L/K quantified after the height
constant and the input coefficient height measured over K. -/
theorem geometricSquarefreeBinaryHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
      (F : Poly K n) (S H : Submodule L (Vec L n)), F.IsHomogeneous 3 → S ≤ H → finrank L H + 1 = n →
      binarySquarefreeOn (MvPolynomial.map (algebraMap K L) F) S H →
      planeHeight S^((finrank K L:ℝ)⁻¹) ≤ C*coeffHeight F^(2/3:ℝ)*planeHeight H^((finrank K L:ℝ)⁻¹) := by
  obtain ⟨c,hc,bound⟩ := squarefreeBinary_fieldHeight n
  refine ⟨c^finrank ℚ K,pow_pos (zero_lt_one.trans_le hc) _,?_⟩
  intro L _ _ _ _ F S H hom sh dim sf
  exact normalizePlaneEstimate F S H c _ (zero_le_one.trans hc) (bound L _ S H (hom.map (algebraMap K L)) sh dim sf)

end DimensionGrowth
