/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.AbsoluteValue.Int

/-! Integral representatives for a bordered Gram determinant. The
separate row and column widths retain precisely the transverse rank
as the exponent of the original Hessian bound. -/

public noncomputable section
open Matrix Module NumberField
namespace DimensionGrowth

theorem integralDet_rowColumnWidths {K ι : Type} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (u v : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (bound : ∀ i j, integralWidth (M i j) (u i * v j)) :
    integralWidth M.det (((Fintype.card ι).factorial:ℝ)^finrank ℚ K * (∏ i, u i) * ∏ j, v j) := by
  classical
  let A : Matrix ι ι (Integers K) := Matrix.of fun i j ↦ ⟨M i j,(bound i j).1⟩
  have integral : (A.det : K) = M.det := RingHom.map_det (algebraMap (Integers K) K) A
  refine ⟨integral ▸ A.det.property,?_⟩
  intro w
  let r := finrank ℚ K
  let U (i) := (u i)^((r:ℝ)⁻¹)
  let V (i) := (v i)^((r:ℝ)⁻¹)
  have nr : r ≠ 0 := finrank_pos.ne'
  have ur (i) : U i^r = u i := Real.rpow_inv_natCast_pow (hu _) nr
  have vr (i) : V i^r = v i := Real.rpow_inv_natCast_pow (hv _) nr
  have entry (i j) : w (M i j) ≤ U i*V j :=
    le_of_pow_le_pow_left₀ nr (mul_nonneg (Real.rpow_nonneg (hu _) _) (Real.rpow_nonneg (hv _) _))
      (((bound i j).2 w).trans_eq (by rw [mul_pow,ur,vr]))
  have det : w M.det ≤ (Fintype.card ι).factorial*((∏ i, U i)*(∏ j, V j)) := by
    rw [Matrix.det_apply]
    refine (w.val.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Equiv.Perm ι, (∏ i, U i)*(∏ j, V j) := Finset.sum_le_sum fun σ _ ↦ by
        rw [w.val.map_units_int_smul,map_prod,← Equiv.prod_comp σ U,← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg w _) (fun i _ ↦ entry (σ i) i)
      _ = _ := by simp [Fintype.card_perm]
  have pow := pow_le_pow_left₀ (apply_nonneg w _) det r
  simpa only [mul_pow,← Finset.prod_pow,ur,vr,mul_assoc] using pow

/-- The two appearances of each defining row contribute its width
squared. The lower-right block contributes one power for each free row. -/
theorem transverseFlag_borderWidth {K : Type} [Field K] [NumberField K] {s R : ℕ}
    (W : Matrix (Fin s) (Fin s ⊕ Fin R) K) (D : Matrix (Fin s ⊕ Fin R) (Fin s ⊕ Fin R) K)
    (w : Fin s → ℝ) (T : ℝ) (units : ∀ i, 1 ≤ w i) (pos : 0 < T)
    (normals : ∀ i j, integralWidth (W i j) (w i)) (tensor : ∀ i j, integralWidth (D i j) T) :
    integralWidth (fromBlocks 0 W Wᵀ D).det
      ((((s+(s+R)).factorial:ℕ):ℝ)^finrank ℚ K * (∏ i, w i)^2 * T^R) := by
  let u : Fin s ⊕ (Fin s ⊕ Fin R) → ℝ := Sum.elim w (fun _ ↦ T)
  let v : Fin s ⊕ (Fin s ⊕ Fin R) → ℝ := Sum.elim (fun i ↦ w i/T) (fun _ ↦ 1)
  have up (i) : 0 ≤ u i := by cases i with | inl j => exact zero_le_one.trans (units _) | inr _ => exact pos.le
  have vp (i) : 0 ≤ v i := by
    cases i with
    | inl j => exact div_nonneg (zero_le_one.trans (units _)) pos.le
    | inr _ => exact zero_le_one
  have bound (i j) : integralWidth (fromBlocks 0 W Wᵀ D i j) (u i*v j) := by
    rcases i with i | i <;> rcases j with j | j
    · refine ⟨isIntegral_zero,fun e ↦ ?_⟩
      simpa only [fromBlocks_apply₁₁,Matrix.zero_apply,map_zero,zero_pow (finrank_pos (R := ℚ) (M := K)).ne']
        using mul_nonneg (up (Sum.inl i)) (vp (Sum.inl j))
    · simpa [u,v] using normals i j
    · simpa [u,v,pos.ne',mul_div_cancel₀, mul_div_cancel_left₀] using normals j i
    · simpa [u,v] using tensor i j
  have estimate := integralDet_rowColumnWidths _ u v up vp bound
  convert estimate using 1
  simp only [u,v,Fintype.card_sum,Fintype.card_fin,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.prod_div_distrib,Fin.prod_const,Finset.prod_const_one]
  field_simp

/-- A simultaneous integral representative for any finite tuple, also
allowing all the selected entries to vanish. -/
theorem balancedIntegralEntries (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1:ℝ), ∀ (ι : Type) [Fintype ι] (z : ι → K), ∃ b : Kˣ,
      ∀ i, integralWidth ((b:K)*z i) (c*Height.mulHeight z) := by
  classical
  obtain ⟨c,hc,choose⟩ := balancedIntegralTuple K
  refine ⟨c,hc,?_⟩
  intro ι _ z
  by_cases zero : z = 0
  · subst z
    exact ⟨1,fun i ↦ ⟨by simp [isIntegral_zero],fun e ↦ by
      simp [zero_pow (finrank_pos (R := ℚ) (M := K)).ne',zero_le_one.trans hc]⟩⟩
  let e := Fintype.equivFin ι
  have ne : z ∘ e.symm ≠ 0 := fun h ↦ zero (funext fun i ↦ by simpa using congrFun h (e i))
  obtain ⟨b,box⟩ := choose _ (z ∘ e.symm) ne
  rw [Height.mulHeight_comp_equiv] at box
  exact ⟨b,fun i ↦ by simpa [Function.comp_def,Units.smul_def] using
    (show integralWidth ((b • (z ∘ e.symm)) (e i)) _ from ⟨box.1 _,box.2 _⟩)⟩

end DimensionGrowth
