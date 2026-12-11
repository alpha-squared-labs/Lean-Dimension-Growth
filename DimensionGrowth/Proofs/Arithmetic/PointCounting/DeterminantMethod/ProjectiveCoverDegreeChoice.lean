/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverCoefficientRange

/-! Choose the determinant degree with the original coefficient-height
exponent and with only one logarithmic loss from the bad primes. -/

@[expose] public noncomputable section
namespace DimensionGrowth

/-- The same integer t supplies the prime cut-off and the degree.
The additive margin U is uniform in both heights. -/
theorem projectiveCover_degreeChoice (e δ : ℕ) (dim : 0 < e) (degree : 0 < δ)
    {E C U : ℝ} (exponent : 1 ≤ E) (cp : 0 ≤ C) (up : 0 ≤ U) :
    ∃ A : ℝ, ∀ T h : ℝ, 2 ≤ T → 1 ≤ h → h ≤ T^E →
      ∃ t : ℕ, 2*δ ≤ t ∧ (t+1:ℕ) ≤ A*projectiveCoverCost e δ T h ∧
        Real.log T ≤ t ∧ Real.log h ≤ t ∧
        let w := Real.log t-Real.log (1+Real.log h)-C
        0 ≤ w ∧ Real.log T-(((e:ℝ)+1)*δ)⁻¹*Real.log h+U ≤
          (e:ℝ)/(e+1)*((δ:ℝ)^((e:ℝ)⁻¹))*w := by
  let g := (δ:ℝ)^((e:ℝ)⁻¹)
  let a := (e:ℝ)/(e+1)*g
  let b := (((e:ℝ)+1)*δ)⁻¹
  let W := Real.exp (C+U/a)
  have ep : 0 < (e:ℝ) := Nat.cast_pos.mpr dim
  have dp : 0 < (δ:ℝ) := Nat.cast_pos.mpr degree
  have gp : 0 < g := Real.rpow_pos_of_pos dp _
  have ap : 0 < a := mul_pos (div_pos ep (by positivity)) gp
  have wo : 1 ≤ W := Real.one_le_exp (add_nonneg cp (div_nonneg up ap.le))
  have wp : 0 < W := zero_lt_one.trans_le wo
  let k := 2*(δ:ℝ)+W*E
  have we : 1 ≤ W*E := one_le_mul_of_one_le_of_one_le wo exponent
  have wk : W ≤ k := (le_mul_of_one_le_right wp.le exponent).trans (by dsimp only [k]; linarith)
  have ek : W*E ≤ k := by dsimp only [k]; linarith
  have ko : 1 ≤ k := we.trans ek
  refine ⟨k+2,?_⟩
  intro T h hT hh coeff
  let cost := projectiveCoverCost e δ T h
  let X := T^(((e:ℝ)+1)/(e*g)) * h^(-1/((e:ℝ)*δ*g))
  have tp : 0 < T := by linarith
  have hp : 0 < h := zero_lt_one.trans_le hh
  have xp : 0 < X := mul_pos (Real.rpow_pos_of_pos tp _) (Real.rpow_pos_of_pos hp _)
  have th := Real.log_nonneg (show 1 ≤ T by linarith)
  have hl := Real.log_nonneg hh
  have two := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have logh : Real.log h ≤ E*Real.log T := (Real.log_le_log hp coeff).trans_eq (Real.log_rpow tp _)
  have eqcost : cost = 1+(Real.log 2+Real.log T)+X*(1+(Real.log 2+Real.log h)) := by
    simp only [cost,projectiveCoverCost,one_div,X,g,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) tp.ne',
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
  have co : 1 ≤ cost := projectiveCoverCost_one_le e δ hT hh
  have lgT : 1+Real.log T ≤ cost := by rw [eqcost]; linarith [mul_nonneg xp.le (by linarith : 0 ≤ 1+(Real.log 2+Real.log h))]
  have lgH : 1+Real.log h ≤ E*cost := by
    linarith [mul_le_mul_of_nonneg_left lgT (zero_le_one.trans exponent)]
  have weighted : X*(1+Real.log h) ≤ cost := by
    rw [eqcost]
    nlinarith only [two,th,mul_nonneg xp.le two]
  let t := ⌈k*cost⌉₊
  have floor : k*cost ≤ (t:ℝ) := Nat.le_ceil _
  have ceiling : (t:ℝ) ≤ k*cost+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans ko) (zero_le_one.trans co))).le
  have leCut (y : ℝ) (hy : y ≤ k) : y*cost ≤ (t:ℝ) :=
    (mul_le_mul_of_nonneg_right hy (zero_le_one.trans co)).trans floor
  have bigδ : 2*(δ:ℝ) ≤ t := (le_mul_of_one_le_right (by positivity) co).trans
    (leCut _ (by dsimp only [k]; linarith))
  have plain : W*(1+Real.log h) ≤ (t:ℝ) := (mul_le_mul_of_nonneg_left lgH wp.le).trans
    ((mul_assoc W E cost).ge.trans (leCut _ ek))
  have high : W*(X*(1+Real.log h)) ≤ (t:ℝ) := (mul_le_mul_of_nonneg_left weighted wp.le).trans (leCut _ wk)
  have hp' : 0 < 1+Real.log h := by linarith
  have base := Real.log_le_log (mul_pos wp hp') plain
  have sharp := Real.log_le_log (mul_pos wp (mul_pos xp hp')) high
  rw [Real.log_mul wp.ne' hp'.ne',show Real.log W=C+U/a from Real.log_exp _] at base
  rw [Real.log_mul wp.ne' (mul_pos xp hp').ne',Real.log_mul xp.ne' hp'.ne',
    show Real.log W=C+U/a from Real.log_exp _] at sharp
  have logX : a*Real.log X=Real.log T-b*Real.log h := by
    rw [show X=_ from rfl,Real.log_mul (Real.rpow_pos_of_pos tp _).ne' (Real.rpow_pos_of_pos hp _).ne',
      Real.log_rpow tp,Real.log_rpow hp]
    dsimp only [a,b]
    field_simp
    ring
  refine ⟨t,by exact_mod_cast bigδ,?_,?_,?_,?_,?_⟩
  · push_cast
    nlinarith only [ceiling,co]
  · exact (by linarith : Real.log T ≤ cost).trans ((le_mul_of_one_le_left (zero_le_one.trans co) ko).trans floor)
  · exact (by linarith : Real.log h ≤ 1+Real.log h).trans
      ((le_mul_of_one_le_left hp'.le wo).trans plain)
  · linarith [div_nonneg up ap.le]
  · change Real.log T-b*Real.log h+U ≤ a*(Real.log t-Real.log (1+Real.log h)-C)
    nlinarith only [mul_le_mul_of_nonneg_left sharp ap.le,logX,mul_div_cancel₀ U ap.ne']

end DimensionGrowth
