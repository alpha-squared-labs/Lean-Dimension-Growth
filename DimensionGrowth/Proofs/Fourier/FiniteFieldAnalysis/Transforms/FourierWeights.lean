/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Uniform Fourier decay of the scaled weights in the two-prime argument. -/

public noncomputable section
open MeasureTheory FourierTransform
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace DimensionGrowth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem correlation_derivative_bound (w : 𝓢(E, ℂ)) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h x : E,
      ‖x‖^k * ‖iteratedFDeriv ℝ m (fun y ↦ w (y+h)*w y) x‖ ≤ C := by
  let C := ∑ i ∈ Finset.range (m+1), (m.choose i:ℝ) *
    SchwartzMap.seminorm ℝ 0 i w * SchwartzMap.seminorm ℝ k (m-i) w
  refine ⟨C, Finset.sum_nonneg (fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (apply_nonneg ..)) (apply_nonneg ..)), ?_⟩
  intro h x
  have hh : ContDiff ℝ ∞ (fun y ↦ w (y+h)) := w.smooth'.comp (contDiff_id.add contDiff_const)
  calc
    _ ≤ ‖x‖^k * ∑ i ∈ Finset.range (m+1), (m.choose i:ℝ) *
        ‖iteratedFDeriv ℝ i (fun y ↦ w (y+h)) x‖ * ‖iteratedFDeriv ℝ (m-i) w x‖ :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hh w.smooth' x (by simp)) (by positivity)
    _ ≤ C := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [iteratedFDeriv_comp_add_right]
      calc
        _ = (m.choose i:ℝ) * ‖iteratedFDeriv ℝ i w (x+h)‖ *
            (‖x‖^k * ‖iteratedFDeriv ℝ (m-i) w x‖) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (w.norm_iteratedFDeriv_le_seminorm ℝ _ _)
          (Nat.cast_nonneg _)) (w.le_seminorm ℝ _ _ _) (by positivity)
          (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ..))

private def correlationWeight (w : 𝓢(E, ℂ)) (h : E) : 𝓢(E, ℂ) where
  toFun x := w (x+h)*w x
  smooth' := (w.smooth'.comp (contDiff_id.add contDiff_const)).mul w.smooth'
  decay' k m := let ⟨C, _, hC⟩ := correlation_derivative_bound w k m; ⟨C, hC h⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The constant depends only on the original Schwartz weight, dimension and
decay exponent. Leibniz puts every power of x on the untranslated factor. -/
theorem correlationFourier_decay (w : 𝓢(E, ℂ)) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ξ : E,
      (1+‖ξ‖)^a * ‖𝓕 (fun x ↦ w (x+h)*w x) ξ‖ ≤ C := by
  let family := Set.range (correlationWeight w)
  have hp := schwartz_withSeminorms ℝ E ℂ
  have hbd : Bornology.IsVonNBounded ℝ family := by
    apply hp.isVonNBounded_iff_seminorm_bounded.mpr
    rintro ⟨k, m⟩
    obtain ⟨C, hC, hbound⟩ := correlation_derivative_bound w k m
    refine ⟨C+1, by linarith, ?_⟩
    rintro _ ⟨h, rfl⟩
    exact lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k m (correlationWeight w h)
      hC (hbound h)) (by linarith)
  let FT := fourierCLM ℝ 𝓢(E, ℂ)
  obtain ⟨M, hM, htail⟩ := (hp.image_isVonNBounded_iff_finset_seminorm_bounded FT).mp
    (hbd.image FT) (Finset.Iic (a, 0))
  refine ⟨2^a*M, by positivity, ?_⟩
  intro h ξ
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (a,0)) le_rfl le_rfl
    (FT (correlationWeight w h)) ξ
  rw [norm_iteratedFDeriv_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (htail _ ⟨_, rfl⟩).le (by positivity))

private theorem fourier_dilate (f : E → ℂ) (t : ℝ) (ht : 0 < t) (ξ : E) :
    𝓕 (fun x ↦ f (t⁻¹ • x)) ξ = t^(Module.finrank ℝ E) • 𝓕 f (t • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← Measure.integral_comp_inv_smul_of_nonneg volume _ ht.le]
  congr 1
  ext x
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-- For the actual dilated weight w(x/t), Fourier scale t and volume factor
t^dim occur simultaneously. The translation h can vary with both primes. -/
theorem scaledCorrelationFourier_decay (w : 𝓢(E, ℂ)) (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ), 0 < t → ∀ h ξ : E,
      (1+t*‖ξ‖)^a * ‖𝓕 (fun x ↦ w (t⁻¹ • (x+h))*w (t⁻¹ • x)) ξ‖ ≤
        C*t^(Module.finrank ℝ E) := by
  obtain ⟨C, hC, hdec⟩ := correlationFourier_decay w a
  refine ⟨C, hC, ?_⟩
  intro t ht h ξ
  simp_rw [smul_add]
  rw [fourier_dilate (fun x ↦ w (x+t⁻¹ • h)*w x) t ht ξ, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos ht _), mul_left_comm, mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le _)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using hdec (t⁻¹ • h) (t • ξ)

/-- The Schwartz factor inserted into the integral-basis Poisson identity. -/
def scaledCorrelationWeight (w : 𝓢(E, ℂ)) (t : ℝ) (ht : 0 < t) (h : E) : 𝓢(E, ℂ) :=
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.ne')⁻¹
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (correlationWeight w (t⁻¹ • h))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem scaledCorrelationWeight_apply (w : 𝓢(E, ℂ)) (t : ℝ) (ht : 0 < t) (h x : E) :
    scaledCorrelationWeight w t ht h x = w (t⁻¹ • (x+h))*w (t⁻¹ • x) := by
  change w (t⁻¹ • x+t⁻¹ • h)*w (t⁻¹ • x) = _
  rw [smul_add]

/-- The Fourier weights occurring in a product of real integral coordinates.
On a dyadic annulus it suffices that one trace coordinate witnesses its
inner radius. The zeroth annulus includes the origin. -/
theorem productCorrelationFourier_annulus (w : 𝓢(ℝ, ℂ)) (a : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] (t : ℝ) (ht : 0 < t) (h ξ : ι → ℝ) (s : ℕ),
      (s = 0 ∨ ∃ i, (2:ℝ)^s ≤ 1+t*|ξ i|) →
      ‖∏ i, 𝓕 (scaledCorrelationWeight w t ht (h i)) (ξ i)‖ ≤
        (C*t)^(Fintype.card ι) * (2:ℝ)^(-((s*a:ℕ):ℤ)) := by
  classical
  obtain ⟨C, hC, hdec⟩ := scaledCorrelationFourier_decay w a
  refine ⟨max C 1, le_max_right .., ?_⟩
  intro ι _ t ht h ξ s hR
  let R (i : ι) := 1+t*|ξ i|
  let f (i : ι) := 𝓕 (scaledCorrelationWeight w t ht (h i)) (ξ i)
  have hR1 (i) : 1 ≤ R i := le_add_of_nonneg_right (mul_nonneg ht.le (abs_nonneg _))
  have hprod (s : Finset ι) : 1 ≤ ∏ i ∈ s, R i := by
    simpa using Finset.prod_le_prod₀ (fun _ _ ↦ (zero_le_one : (0:ℝ) ≤ 1)) (fun i (_ : i ∈ s) ↦ hR1 i)
  have hW (i) : (R i)^a * ‖f i‖ ≤ max C 1*t := by
    have heq : (scaledCorrelationWeight w t ht (h i) : ℝ → ℂ) =
        fun x ↦ w (t⁻¹ • (x+h i))*w (t⁻¹ • x) := funext (scaledCorrelationWeight_apply w t ht (h i))
    simpa only [f, SchwartzMap.fourier_coe, heq, R, Real.norm_eq_abs, Module.finrank_self, pow_one] using
      (hdec t ht (h i) (ξ i)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg ht.le _))
  have hrad : (2:ℝ)^s ≤ ∏ i, R i := by
    rcases hR with rfl | ⟨i, hi⟩
    · simpa using hprod Finset.univ
    · rw [← Finset.mul_prod_erase _ R (Finset.mem_univ i)]
      exact hi.trans (le_mul_of_one_le_right (zero_le_one.trans (hR1 i))
        (hprod _))
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  change ‖∏ i, f i‖ * _ ≤ _
  rw [norm_prod, pow_mul, mul_comm]
  calc
    _ ≤ (∏ i, R i)^a * ∏ i, ‖f i‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrad _) (by positivity)
    _ = ∏ i, (R i)^a * ‖f i‖ := by rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ ∏ _i : ι, max C 1*t :=
      Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (hR1 i)) _) (norm_nonneg _))
        (fun i _ ↦ hW i)
    _ = _ := by simp

end DimensionGrowth
