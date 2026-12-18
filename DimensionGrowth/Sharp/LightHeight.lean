/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinarySquare
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldSquareHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldSquareFrame
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FivefoldSquareFrame. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

theorem squareHeight (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 < A) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K 9) (G : Poly K 7) (L : Vec K 9 →ₗ[K] Vec K 7)
      (w : Vec ℝ 7) (t : K) (B : ℝ), geoForm 3 F → effective F = 7 → Function.Surjective L →
      (∀ x, eval x F = eval (L x) G) → normalWeights G w → w (Tuple.sort w 6) ≤ 1/2 →
      (∀ R ≥ (1:ℝ), L '' integralBox K 9 R ⊆ rectBox (fun i ↦ A*R*(A*coeffHeight F)^(w i))) →
      1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) →
      (∃ j c, c ≠ 0 ∧ ∀ x, binaryParameterMap L (Tuple.sort w) x = 0 →
        eval x (pderiv j F) = c*(binarySquareMap L (Tuple.sort w) t x 0)^2) →
      planeHeight (LinearMap.ker (binarySquareMap L (Tuple.sort w) t)) ≤ C*B^(19/10:ℝ) := by
  obtain ⟨D,hD,height⟩ := polarSquare_kernelHeight K 9 6
  let C := D*A^14
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hA.le)
  refine ⟨C,hc,?_⟩
  rintro F G L w t B geo rank onto factor weights light frame hB low ⟨j,c,nc,polar⟩
  let σ := Tuple.sort w
  let H := A*coeffHeight F
  let u := w ∘ σ
  let Q := binarySquareMap L σ t
  let M := Q.toMatrix'
  let R : Vec ℝ 6 := Fin.cons 1 (fun i : Fin 5 ↦ A*H^(u (i.castAdd 2)))
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA.le (Height.one_le_mulHeight _)
  have unit (i) : 1 ≤ R i := Fin.cases le_rfl (fun h ↦ one_le_mul_of_one_le_of_one_le hA.le
    (Real.one_le_rpow ho (weights.1 _).1)) i
  have surM : Function.Surjective M.mulVec := by
    intro z
    obtain ⟨x,_,hx⟩ := binarySquareMap_lift onto σ t 0 z
    exact ⟨x,(Q.toMatrix'_mulVec x).trans hx⟩
  have ind : LinearIndependent K M.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,M.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surM])
  have rows (i : Fin 6) (hi : i ≠ 0) : M.row i ∈ integralBox K 9 (R i) := by
    obtain ⟨h,rfl⟩ := Fin.exists_succ_eq.mpr hi
    have row (a : Fin 9) : M.row h.succ a = L (Pi.single a 1) (σ (h.castAdd 2)) := by
      simp [M,Q,LinearMap.toMatrix'_apply,Matrix.row,binarySquareMap]
    have entry (a : Fin 9) : integralWidth (M.row h.succ a) (R h.succ) := by
      have point : Pi.single a (1:K) ∈ integralBox K 9 1 := by
        constructor
        · intro b; by_cases eq : b = a <;> simp [eq,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
        · intro b v; by_cases eq : b = a <;> simp [eq,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
      rw [row]
      simpa only [R,H,u,Function.comp_apply,Fin.cons_succ,mul_one] using frame 1 le_rfl ⟨_,point,rfl⟩ (σ (h.castAdd 2))
    exact ⟨fun a ↦ (entry a).1,fun a ↦ (entry a).2⟩
  have detect (x) (zero : ∀ h, h ≠ 0 → M.mulVec x h = 0) :
      eval x (pderiv j F) = c*(M.mulVec x 0)^2 := by
    rw [show M.mulVec x = Q x from Q.toMatrix'_mulVec x] at zero ⊢
    apply polar
    funext h
    simpa only [Q,binarySquareMap_coordinates,Fin.cons_succ,Pi.zero_apply] using zero h.succ h.succ_ne_zero
  have restrict := height F M R 0 j c geo.1 ind unit rows nc detect
  change planeHeight (LinearMap.ker Q.toMatrix'.mulVecLin)^2 ≤ D*coeffHeight F*(cofactorWidth R 0)^2 at restrict
  rw [LinearMap.mulVecLin_toMatrix'] at restrict
  have sorted : Monotone u := Tuple.monotone_sort w
  have geoG := surjectiveQuotient_geoForm L onto geo factor
  have rankG := (surjectiveQuotient_effective L onto factor).symm.trans rank
  have triple : u 0 + u 1 + u 5 ≤ 1 := cubicPartial_weightTriple (m := 5) geoG.1 rankG weights
  have budget : (∑ i : Fin 5, u (i.castAdd 2)) ≤ 2 := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_four]
    change u 0+u 1+u 2+u 3+u 4 ≤ 2
    change u 6 ≤ 1/2 at light
    linarith [sorted (by decide : (2:Fin 7) ≤ 5),sorted (by decide : (3:Fin 7) ≤ 6),sorted (by decide : (4:Fin 7) ≤ 6)]
  have cof : cofactorWidth R 0 ≤ A^5*H^2 := calc
    _ = ∏ i, R i := by simpa only [R,Fin.cons_zero,mul_one] using cofactorWidth_mul R 0
    _ = A^5*H^(∑ i : Fin 5, u (i.castAdd 2)) := by
      rw [Fin.prod_univ_succ]
      simp only [R,Fin.cons_zero,Fin.cons_succ,one_mul,Finset.prod_mul_distrib,Fin.prod_const,
        Real.rpow_sum_of_pos (zero_lt_one.trans_le ho)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ho budget).trans_eq (Real.rpow_two H))
      (by positivity)
  have hf : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have fifth : coeffHeight F^5 ≤ B^(19/5:ℝ) := calc
    _ ≤ (B^(19/25:ℝ))^5 := pow_le_pow_left₀ hf low _
    _ = B^((19/25:ℝ)*5) := by rw [Real.rpow_mul (zero_le_one.trans hB),Real.rpow_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (zero_le_one.trans hc) (Real.rpow_nonneg (zero_le_one.trans hB) _))
  calc
    _ ≤ _ := restrict
    _ ≤ D*coeffHeight F*(A^5*H^2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.prod_nonneg fun h _ ↦ zero_le_one.trans (unit h)) cof 2) (mul_nonneg (zero_le_one.trans hD) hf)
    _ = C*coeffHeight F^5 := by dsimp only [C,H]; ring
    _ ≤ C*B^(19/5:ℝ) := mul_le_mul_of_nonneg_left fifth (zero_le_one.trans hc)
    _ ≤ (C*B^(19/10:ℝ))^2 := by rw [mul_pow,← Real.rpow_mul_natCast (zero_le_one.trans hB),show (19/10:ℝ)*((2:ℕ):ℝ) = 19/5 by norm_num]; exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 2)) (by positivity)

end DimensionGrowth.SharpHeavy
