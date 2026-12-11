/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputBorderHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputBorderHeight

/-! The nonsingular binary output on a flag over a varying field of
definition. Its bordered determinant is an integral quadratic in the
same three Segre factors over every number field. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

private theorem binaryOutput_fieldBorder (n : ℕ) : ∃ c ≥ (1:ℝ), ∀ (L : Type) [Field L] [NumberField L]
    (a : Vec L n) (p : (Fin 3 → Fin n) → L) (F : Poly L n), F.IsHomogeneous 3 →
    Height.mulHeight (fun t : (Fin 4 → Fin n) × (Fin 3 → Fin n) ↦
      binaryBorder (a ∘ t.2) ((hessian F (binaryOutputLift p t.1)).submatrix t.2 t.2)) ≤
      (c^finrank ℚ L * (Height.mulHeight a * Height.mulHeight p * coeffHeight F))^2 := by
  classical
  obtain ⟨D,hD,upper⟩ := rationalHessianSamples_height (fun t : TensorIndex n ↦ Pi.single t.1 (1:ℚ))
    (fun t ↦ t.2.1) (fun t ↦ t.2.2)
  obtain ⟨C,hC,eval⟩ := integerFormFamily_height (borderPolynomial (n := n) ℤ)
    (borderPolynomial_homogeneous (k := ℤ))
  refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,?_⟩
  intro L _ _ a p F hom
  have bc (t : BorderIndex n) : MvPolynomial.map (Int.castRingHom L) (borderPolynomial ℤ t) = borderPolynomial L t := by
    simp [borderPolynomial,weightedEntry]
  have applied := eval L (borderSegre a p F)
  have val (t : BorderIndex n) : aeval (borderSegre a p F) (borderPolynomial ℤ t) =
      binaryBorder (a ∘ t.2) ((hessian F (binaryOutputLift p t.1)).submatrix t.2 t.2) := by
    rw [aeval_def,← eval_map,show algebraMap ℤ L = Int.castRingHom L from rfl,bc]
    exact borderPolynomial_value a p hom t
  rw [funext val] at applied
  have tensor : Height.mulHeight (hessianTensor F) ≤ D^finrank ℚ L * coeffHeight F := by
    change Height.mulHeight (fun i : TensorIndex n ↦ hessian F (Pi.single i.1 1) i.2.1 i.2.2) ≤ _
    simpa only [map_coordinateAxis] using upper L F hom.totalDegree_le
  let v (t : (Fin 3 → Fin n) × TensorIndex n) := p t.1 * hessianTensor F t.2
  have segre : Height.mulHeight (borderSegre a p F) ≤
      D^finrank ℚ L * (Height.mulHeight a * Height.mulHeight p * coeffHeight F) := by
    calc _ ≤ Height.mulHeight a * Height.mulHeight v := segreHeight_le a v
         _ ≤ Height.mulHeight a * (Height.mulHeight p * Height.mulHeight (hessianTensor F)) :=
           mul_le_mul_of_nonneg_left (segreHeight_le p _) (Height.mulHeight_pos _).le
         _ ≤ Height.mulHeight a * (Height.mulHeight p * (D^finrank ℚ L * coeffHeight F)) := by gcongr
         _ = _ := by ring
  have cu : 1 ≤ C^finrank ℚ L := one_le_pow₀ hC
  calc _ ≤ C^finrank ℚ L * Height.mulHeight (borderSegre a p F)^2 := applied
       _ ≤ (C^finrank ℚ L * Height.mulHeight (borderSegre a p F))^2 := by
         rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ cu (by decide)) (sq_nonneg _)
       _ ≤ (C^finrank ℚ L * (D^finrank ℚ L * (Height.mulHeight a * Height.mulHeight p * coeffHeight F)))^2 := by
         gcongr
       _ = _ := by rw [mul_pow C D]; ring

/-- Over every L the same coefficient base c works, raised to [L:ℚ].
The cubic and the entire original flag may both be defined over L. -/
theorem binaryOutput_fieldHeight (n : ℕ) : ∃ c ≥ (1:ℝ), ∀ (L : Type) [Field L] [NumberField L]
    (F : Poly L n) (E S H : Submodule L (Vec L n)), F.IsHomogeneous 3 → oneBinaryOutput F E S H →
      planeHeight E ≤ c^finrank ℚ L * coeffHeight F * planeHeight H := by
  classical
  obtain ⟨c,hc,border⟩ := binaryOutput_fieldBorder n
  refine ⟨c,hc,?_⟩
  intro L _ _ F E S H hom flag
  obtain ⟨a,u,B,Q,_,size,nQ,indW,indP,_,kerP,restrict⟩ := binaryOutput_originalFrame hom flag
  let W := prependFlagRow a B
  let P := prependFlagRow u W
  let p := rowMinor W
  let e := rowMinor P
  obtain ⟨d,hd⟩ := some_minor_ne_zero W indW
  obtain ⟨j,hj⟩ := some_minor_ne_zero P indP
  have np : p^2 ≠ 0 := fun eq ↦ pow_ne_zero 2 hd (congrFun eq d)
  have ne : e^2 ≠ 0 := fun eq ↦ pow_ne_zero 2 hj (congrFun eq j)
  have vals (t : (Fin 4 → Fin n) × (Fin 3 → Fin n)) :
      binaryBorder (a ∘ t.2) ((hessian F (binaryOutputLift p t.1)).submatrix t.2 t.2) =
        ((4*Q.det) • (fun z : (Fin 4 → Fin n) × (Fin 3 → Fin n) ↦ (e^2) z.1 * (p^2) z.2)) t :=
    (binaryOutput_border_identity a u B Q F restrict t.1 t.2).trans (mul_assoc ..)
  have bound := border L a p F hom
  rw [funext vals,Height.mulHeight_smul_eq_mulHeight _ (mul_ne_zero (by norm_num : (4:L) ≠ 0) nQ),
    Height.mulHeight_fun_mul_eq ne np,Height.mulHeight_pow,Height.mulHeight_pow,← mul_pow] at bound
  have cp : 0 ≤ c^finrank ℚ L := pow_nonneg (zero_le_one.trans hc) _
  have hp : 0 < coeffHeight F := Height.mulHeight_pos _
  have roots := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg cp (mul_nonneg (mul_nonneg (Height.mulHeight_pos _).le (Height.mulHeight_pos _).le) hp.le)) bound
  have cancel : Height.mulHeight e ≤ c^finrank ℚ L * coeffHeight F * Height.mulHeight a :=
    (mul_le_mul_iff_of_pos_right (Height.mulHeight_pos p)).mp (roots.trans_eq (by ring))
  rw [show planeHeight E = Height.mulHeight e from (congrArg planeHeight kerP).symm.trans (commonKernel_planeHeight P indP)]
  exact cancel.trans (mul_le_mul_of_nonneg_left size (mul_nonneg cp hp.le))

/-- The single-output inequality with the field of definition quantified
after the original field, ambient dimension, and one height constant. -/
theorem geometricBinaryOutputHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
      (F : Poly K n) (E S H : Submodule L (Vec L n)), F.IsHomogeneous 3 →
      oneBinaryOutput (MvPolynomial.map (algebraMap K L) F) E S H →
      planeHeight E^((finrank K L:ℝ)⁻¹) ≤ C*coeffHeight F*planeHeight H^((finrank K L:ℝ)⁻¹) := by
  obtain ⟨c,hc,bound⟩ := binaryOutput_fieldHeight n
  refine ⟨c^finrank ℚ K,pow_pos (zero_lt_one.trans_le hc) _,?_⟩
  intro L _ _ _ _ F E S H hom flag
  have b := bound L _ E S H (hom.map (algebraMap K L)) flag
  simpa only [Real.rpow_one] using normalizePlaneEstimate F E H c 1 (zero_le_one.trans hc) (by simpa using b)

end DimensionGrowth
