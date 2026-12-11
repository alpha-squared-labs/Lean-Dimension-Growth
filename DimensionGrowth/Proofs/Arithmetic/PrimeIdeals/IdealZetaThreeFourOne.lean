/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.IdealNormConvolution
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.NumberTheory.LSeries.Injectivity

/-! The classical three-frequency inequality for the Dedekind zeta
function. The actual Dirichlet coefficients of its logarithmic derivative
are nonnegative. Along a horizontal line this makes the squared norm of
the three-factor product decreasing, with limit one at infinity. -/

public noncomputable section
open NumberField Complex Filter
open scoped BigOperators Topology
namespace DimensionGrowth

private theorem term_threeFourOne (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (x t : ℝ) (n : ℕ) :
    0 ≤ (3*LSeries.term (fun k ↦ (b k : ℂ)) x n +
      4*LSeries.term (fun k ↦ (b k : ℂ)) (x+I*t) n +
        LSeries.term (fun k ↦ (b k : ℂ)) (x+2*I*t) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let z := ((n:ℂ)^(I*t))⁻¹
  let a := b n / (n:ℝ)^x
  have a0 : 0 ≤ a := div_nonneg (hb n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have normZ : ‖z‖ = 1 := by
    simp [z, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), mul_re]
  have hz := sq_norm_sub_sq_re z
  rw [normZ] at hz
  have trig : 0 ≤ 3+4*z.re+(z^2).re := by
    rw [pow_two, mul_re]
    nlinarith [sq_nonneg (1+z.re)]
  have atX : (b n : ℂ)/(n:ℂ)^(x:ℂ) = (a:ℂ) := by
    simp only [a, ofReal_div, ofReal_cpow (Nat.cast_nonneg _) _, ofReal_natCast]
  have second : (n:ℂ)^(2*I*t) = ((n:ℂ)^(I*t))^2 := by
    rw [show (2:ℂ)*I*t = I*t+I*t by ring, cpow_add _ _ (Nat.cast_ne_zero.mpr hn), pow_two]
  simp only [LSeries.term_of_ne_zero hn, cpow_add _ _ (Nat.cast_ne_zero.mpr hn), second,
    ← div_div, atX]
  change 0 ≤ (3*(a:ℂ)+4*((a:ℂ)/((n:ℂ)^(I*t)))+(a:ℂ)/((n:ℂ)^(I*t))^2).re
  rw [show 3*(a:ℂ)+4*((a:ℂ)/((n:ℂ)^(I*t)))+(a:ℂ)/((n:ℂ)^(I*t))^2 =
      (a:ℂ)*(3+4*z+z^2) by dsimp only [z]; simp only [div_eq_mul_inv, inv_pow]; ring]
  simpa [mul_re] using mul_nonneg a0 trig

private theorem series_threeFourOne (K : Type) [Field K] [NumberField K] (x t : ℝ) (hx : 1 < x) :
    let B := LSeries (fun n ↦ (idealMangoldtCoeff K n : ℂ))
    0 ≤ (3*B x+4*B (x+I*t)+B (x+2*I*t)).re := by
  have h (c : ℂ) (hc : 1 < c.re) := (idealMangoldtCoeff_summable K hc).LSeriesHasSum
  have h₀ := (h (x:ℂ) hx).mul_left 3
  have h₁ := (h (x+I*t) (by simpa [mul_re] using hx)).mul_left 4
  have h₂ := h (x+2*I*t) (by simpa [mul_re] using hx)
  exact (Complex.hasSum_re ((h₀.add h₁).add h₂)).nonneg (term_threeFourOne _ (idealMangoldtCoeff_nonneg K) x t)

private theorem zeta_horizontal_limit (K : Type) [Field K] [NumberField K] (t : ℝ) :
    Tendsto (fun x : ℝ ↦ dedekindZeta K (x+I*t)) atTop (𝓝 1) := by
  let a (n : ℕ) : ℂ := Nat.card {J : Ideal (𝓞 K) // J.absNorm = n}
  let f (n : ℕ) := a n/(n:ℂ)^(I*t)
  have shift (x : ℝ) : LSeries.term f x = LSeries.term a (x+I*t) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero hn, f, cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
    ring
  have summable : LSeriesSummable f (2:ℝ) := by
    change Summable (LSeries.term f (2:ℝ))
    rw [shift]
    exact idealNormCoeff_summable K (by norm_num [mul_re])
  have limit := LSeries.tendsto_atTop (summable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
  have h1 : f 1 = 1 := by simp [f, a]
  rw [h1] at limit
  refine limit.congr (fun x ↦ ?_)
  exact congrArg tsum (shift x)

/-- Along the real parameter, the derivative of the squared norm of a
solution of `F' = -B F` has the sign of `-Re B`. -/
private theorem normSq_derivative {F : ℝ → ℂ} {B : ℂ} {x : ℝ}
    (hf : HasDerivAt F (-(B*F x)) x) :
    HasDerivAt (fun y ↦ normSq (F y)) (-2*B.re*normSq (F x)) x := by
  have hR := reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hI := imCLM.hasFDerivAt.comp_hasDerivAt x hf
  convert (hR.mul hR).add (hI.mul hI) using 1
  · rfl
  · simp [normSq_apply, mul_re, mul_im]
    ring

/-- On every horizontal line to the right of one, the norm of the
three-frequency zeta product is at least one. -/
theorem idealZeta_threeFourOne (K : Type) [Field K] [NumberField K] {x : ℝ} (hx : 1 < x) (t : ℝ) :
    1 ≤ ‖dedekindZeta K x ^ 3 * dedekindZeta K (x+I*t) ^ 4 * dedekindZeta K (x+2*I*t)‖ := by
  let Z := dedekindZeta K
  let B := LSeries (fun n ↦ (idealMangoldtCoeff K n : ℂ))
  let F (y : ℝ) := Z y ^ 3 * Z (y+I*t) ^ 4 * Z (y+2*I*t)
  let C (y : ℝ) := 3*B y+4*B (y+I*t)+B (y+2*I*t)
  have derivative (y : ℝ) (hy : 1 < y) : HasDerivAt F (-(C y*F y)) y := by
    have shift (c : ℂ) (hc : c.re = 0) : HasDerivAt (fun u : ℝ ↦ Z (u+c)) (-(B (y+c)*Z (y+c))) y :=
      ((idealZeta_hasDerivAt_mangoldt K (s := (y:ℂ)+c) (by simpa [hc] using hy)).comp_add_const _ _).comp_ofReal
    have d₀ := (idealZeta_hasDerivAt_mangoldt K (s := y) hy).comp_ofReal.pow 3
    have d₁ := (shift (I*t) (by simp [mul_re])).pow 4
    have d₂ := shift (2*I*t) (by simp [mul_re])
    convert (d₀.mul d₁).mul d₂ using 1
    dsimp [C,F,Z,B]
    ring
  have diff (y : ℝ) (hy : 1 < y) := normSq_derivative (derivative y hy)
  have dec : AntitoneOn (fun y ↦ normSq (F y)) (Set.Ioi 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun y hy ↦ (diff y hy).continuousAt.continuousWithinAt
    · exact fun y hy ↦ (diff y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      rw [(diff y hy').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (series_threeFourOne K y t hy')) (normSq_nonneg _)
  have lim0 : Tendsto (fun y : ℝ ↦ Z y) atTop (𝓝 1) := by simpa [Z] using zeta_horizontal_limit K 0
  have lim2 : Tendsto (fun y : ℝ ↦ Z (y+2*I*t)) atTop (𝓝 1) := by
    simpa only [show (2:ℂ)*I*t = I*((2*t:ℝ):ℂ) by push_cast; ring] using zeta_horizontal_limit K (2*t)
  have lim : Tendsto F atTop (𝓝 1) := by
    simpa only [one_pow, one_mul] using (((lim0.pow 3).mul ((zeta_horizontal_limit K t).pow 4)).mul lim2)
  have limSq : Tendsto (fun y ↦ normSq (F y)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, map_one] using (continuous_normSq.tendsto 1).comp lim
  have lower : 1 ≤ normSq (F x) := le_of_tendsto limSq (by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact dec hx (hx.trans_le hy) hy)
  rw [normSq_eq_norm_sq] at lower
  change 1 ≤ ‖F x‖
  nlinarith [norm_nonneg (F x)]

end DimensionGrowth
