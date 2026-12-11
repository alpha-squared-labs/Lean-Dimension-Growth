/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierWeights
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Fourier inversion transfers estimates for additive twists of a finite sum
to the same sum with its original translated Schwartz weight at both endpoints.
A fixed polynomial loss in the real frequency is allowed. -/

public noncomputable section
open MeasureTheory FourierTransform
open scoped Classical SchwartzMap RealInnerProductSpace

namespace DimensionGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The constants only depend on the original cutoff, the power of the
frequency loss, and the Euclidean space. The finite set, its coefficient
function, the sampled points, and the endpoint separation can all vary. -/
theorem schwartzCorrelation_modulatedSum (w : 𝓢(E,ℂ)) (a : ℕ) :
    ∃ C>0, ∀ {ι : Type*} (T : Finset ι) (x : ι → E) (g : ι → ℂ) (h : E) {M : ℝ}, 0≤M →
      (∀ ξ : E, ‖∑ j ∈ T, (Real.fourierChar ⟪ξ,x j⟫:ℂ) * g j‖ ≤ M*(1+‖ξ‖)^a) →
      ‖∑ j ∈ T, w (x j+h)*w (x j)*g j‖ ≤ C*M := by
  let d := Module.finrank ℝ E+1
  let density (ξ : E) := ((1+‖ξ‖)^d)⁻¹
  have hdensity : Integrable density := by
    have hd : (Module.finrank ℝ E:ℝ)<d := by dsimp only [d];push_cast;linarith
    have same (ξ : E) : (1+‖ξ‖)^(-(d:ℝ)) = density ξ := by
      rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
    simpa only [same] using (integrable_one_add_norm (μ:=volume) hd)
  obtain ⟨c,cp,decay⟩ := correlationFourier_decay w (a+d)
  let D := ∫ ξ, density ξ
  have dnon : 0≤D := integral_nonneg fun ξ ↦ by dsimp only [density];positivity
  refine ⟨c*D+1,by positivity,?_⟩
  intro ι T x g h M mnon bound
  let f := scaledCorrelationWeight w 1 (by norm_num) h
  have val (y : E) : f y=w (y+h)*w y := by simp [f,scaledCorrelationWeight_apply]
  let F : 𝓢(E,ℂ) := 𝓕 f
  let χ (ξ : E) (j : ι) : ℂ := Real.fourierChar ⟪ξ,x j⟫
  let S (ξ : E) := ∑ j ∈ T, χ ξ j*g j
  have hint (j : ι) : Integrable fun ξ ↦ χ ξ j * F ξ := by
    apply F.integrable.norm.mono'
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul _ F.continuous
      exact (continuous_induced_dom.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const)))
    · filter_upwards with ξ
      simp [χ]
  have recover (j : ι) : f (x j)=∫ ξ, χ ξ j*F ξ := by
    have inv := congrFun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) (x j)
    rw [Real.fourierInv_eq] at inv
    simpa only [χ,F,SchwartzMap.fourier_coe,Circle.smul_def,smul_eq_mul] using inv.symm
  have sum_eq : (∑ j ∈ T,w (x j+h)*w (x j)*g j) = ∫ ξ,F ξ*S ξ := by
    simp_rw [←val,recover,←integral_mul_const]
    rw [←integral_finsetSum T (fun j _ ↦ (hint j).mul_const (g j))]
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have weight (ξ : E) : ‖F ξ‖*(1+‖ξ‖)^a ≤ c*density ξ := by
    have v : (f:E→ℂ) = fun y ↦ w (y+h)*w y := funext val
    have est := decay h ξ
    rw [←v,←SchwartzMap.fourier_coe,pow_add] at est
    apply (le_div_iff₀ (by positivity : 0<(1+‖ξ‖)^d)).mpr
    simpa only [mul_assoc,mul_comm,mul_left_comm,F] using est
  rw [sum_eq]
  calc
    _ ≤ ∫ ξ,(c*M)*density ξ := by
      apply norm_integral_le_of_norm_le (hdensity.const_mul (c*M))
      filter_upwards with ξ
      rw [norm_mul]
      calc
        _ ≤ ‖F ξ‖*(M*(1+‖ξ‖)^a) := mul_le_mul_of_nonneg_left (bound ξ) (norm_nonneg _)
        _ = (‖F ξ‖*(1+‖ξ‖)^a)*M := by ring
        _ ≤ (c*density ξ)*M := mul_le_mul_of_nonneg_right (weight ξ) mnon
        _ = _ := by ring
    _ = (c*D)*M := by rw [integral_const_mul];dsimp only [D];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) mnon

end DimensionGrowth
