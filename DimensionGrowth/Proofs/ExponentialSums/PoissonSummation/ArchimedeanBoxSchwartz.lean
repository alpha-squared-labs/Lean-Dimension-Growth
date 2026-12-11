/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Polars
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierWeights
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The actual archimedean weight in the codimension-four correlation, including
complex places, as a Schwartz function on the Minkowski embedding. -/

@[expose] public noncomputable section
open NumberField NumberField.mixedEmbedding FourierTransform MeasureTheory
open scoped Classical ContDiff SchwartzMap

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem smoothBump_nonneg_argument {r : ℝ} (hr : 0≤r) :
    smoothBump r = Real.exp (1/3) * expNegInvGlue (4-r^2) := by
  by_cases h : r<2
  · have h' : 0<4-r^2 := by nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < 2+r)]
    rw [smoothBump,ite_eq_left h,expNegInvGlue,ite_eq_right h'.not_ge,←Real.exp_add,sub_eq_add_neg]
    simp only [one_div]
  · have h' : 4-r^2≤0 := by nlinarith [sq_nonneg (r-2)]
    simp [smoothBump,h,expNegInvGlue.zero_of_nonpos h']

private theorem placeBump_contDiff (v : InfinitePlace K) :
    ContDiff ℝ ∞ (fun x : mixedSpace K ↦ smoothBump (normAtPlace v x)) := by
  simp_rw [smoothBump_nonneg_argument (normAtPlace_nonneg v _)]
  apply contDiff_const.mul
  apply expNegInvGlue.contDiff.comp
  apply contDiff_const.sub
  rcases InfinitePlace.isReal_or_isComplex v with h | h
  · simp_rw [normAtPlace_apply_of_isReal h]
    exact ContDiff.norm_sq ℝ (by fun_prop)
  · simp_rw [normAtPlace_apply_of_isComplex h]
    exact ContDiff.norm_sq ℂ (by fun_prop)

def minkowskiBoxBump (x : Vec (mixedSpace K) n) : ℝ :=
  ∏ i, ∏ v : InfinitePlace K, smoothBump (normAtPlace v (x i))

theorem minkowskiBoxBump_contDiff : ContDiff ℝ ∞ (minkowskiBoxBump (K:=K) (n:=n)) := by
  unfold minkowskiBoxBump
  refine contDiff_prod fun i _ ↦ contDiff_prod fun v _ ↦ ?_
  exact (placeBump_contDiff v).comp (by fun_prop)

theorem minkowskiBoxBump_compact : HasCompactSupport (minkowskiBoxBump (K:=K) (n:=n)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)]
  intro i
  rw [norm_eq_sup'_normAtPlace, Finset.sup'_le_iff]
  intro v _
  have nz := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp
    (show (∏ i, ∏ v : InfinitePlace K, smoothBump (normAtPlace v (x i)))≠0 from hx)
    i (Finset.mem_univ i)) v (Finset.mem_univ v)
  exact (lt_of_not_ge fun h ↦ nz (by simp [smoothBump,not_lt.mpr h])).le

/-- The full original box cutoff pulled back along any system of real linear
coordinates on the Minkowski space of an integral tuple. -/
def archimedeanBoxSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] Vec (mixedSpace K) n) : 𝓢(E,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e
    (((minkowskiBoxBump_compact (K:=K) (n:=n)).comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (minkowskiBoxBump_contDiff (K:=K) (n:=n))))

/-- At every integral point and positive height, the weight is the product of the coordinate bump
functions over all archimedean places. -/
theorem archimedeanBoxSchwartz_lattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] Vec (mixedSpace K) n) (x : Vec (𝓞 K) n) {B : ℝ} (bp : 0<B) :
    archimedeanBoxSchwartz e ((B^(1/(Module.finrank ℚ K:ℝ)))⁻¹ •
      e.symm (fun i ↦ mixedEmbedding K (x i:K))) = (boxWeight B x:ℂ) := by
  let t := B^(1/(Module.finrank ℚ K:ℝ))
  have tp : 0<t := Real.rpow_pos_of_pos bp _
  change ((minkowskiBoxBump (e (t⁻¹ • e.symm _)):ℝ):ℂ) = _
  rw [map_smul,e.apply_symm_apply]
  congr 1
  unfold minkowskiBoxBump boxWeight
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Pi.smul_apply,normAtPlace_smul,abs_of_pos (inv_pos.mpr tp),normAtPlace_apply,div_eq_inv_mul]

/-- Rapid Fourier decay of the exact two-endpoint weight, uniform in the
translation and dilation, in particular in integral-basis coordinates. -/
theorem archimedeanBoxCorrelation_fourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃L[ℝ] Vec (mixedSpace K) n) (a : ℕ) :
    ∃ C>0, ∀ t>0, ∀ h ξ : E,
      (1+t*‖ξ‖)^a *
        ‖𝓕 (fun y ↦ archimedeanBoxSchwartz e (t⁻¹ • (y+h))*archimedeanBoxSchwartz e (t⁻¹ • y)) ξ‖
        ≤ C*t^(Module.finrank ℝ E) :=
  scaledCorrelationFourier_decay (archimedeanBoxSchwartz e) a

end DimensionGrowth
