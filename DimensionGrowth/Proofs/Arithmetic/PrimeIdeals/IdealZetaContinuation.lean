/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.IdealCountPowerSaving
public import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity

/-! Continuation across the line of convergence using the ordinary ideal
count. Partial summation is applied to the coefficients after subtracting the
linear density. The resulting Mellin integral has no pole in the open strip. -/

public noncomputable section
open NumberField Finset MeasureTheory Filter Asymptotics
open scoped BigOperators Topology nonZeroDivisors
namespace DimensionGrowth

private theorem mellinStep_eq (f : ℕ → ℂ) (s : ℂ) :
    mellin (fun t : ℝ ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, f k) (-s) =
      ∫ t in Set.Ioi (1:ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t : ℂ)^(-(s+1)) := by
  rw [mellin, ← integral_Ici_eq_integral_Ioi (x := (1:ℝ))]
  simp only [smul_eq_mul, show -(s+1) = -s-1 by ring, mul_comm (a := (_ : ℂ)^(_ : ℂ))]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t ht ↦ zero_lt_one.trans_le (Set.mem_Ici.mp ht))
  intro t ht
  have small : t < 1 := lt_of_not_ge ht.2
  simp [Nat.floor_eq_zero.mpr small]

private theorem mellinStep_differentiable (f : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (growth : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ)^r) :
    DifferentiableOn ℂ (fun s : ℂ ↦ mellin (fun t : ℝ ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, f k) (-s))
      {s | r < s.re} := by
  let F (t : ℝ) := ∑ k ∈ Icc 1 ⌊t⌋₊, f k
  have localInt : LocallyIntegrableOn F (Set.Ioi 0) := by
    have h : LocallyIntegrableOn F (Set.Ici 0) := by
      simpa [F] using locallyIntegrableOn_mul_sum_Icc f (m := 1) (le_refl (0:ℝ))
        (locallyIntegrableOn_const (1 : ℂ))
    exact h.mono_set Set.Ioi_subset_Ici_self
  have top : F =O[atTop] fun t ↦ t^r := by
    refine (growth.comp_tendsto tendsto_nat_floor_atTop).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg ht r),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) r), one_mul] using
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht) hr
  intro s hs
  have bottom : F =O[𝓝[>] 0] fun t ↦ t^(-((-s).re-1)) := by
    apply IsBigO.of_bound 0
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
    simp [F, Nat.floor_eq_zero.mpr ht.2]
  have hm := mellin_differentiableAt_of_isBigO_rpow (a := -r) localInt
    (by simpa only [neg_neg] using top) (show (-s).re < -r from by simpa using hs)
    bottom (sub_one_lt _)
  exact (hm.comp s differentiableAt_id.neg).differentiableWithinAt

variable (K : Type) [Field K] [NumberField K]

/-- A positive norm fibre inside any sufficiently large integral ideal cutoff. -/
theorem integralIdealsOfNorm_card {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    ((integralIdealsUpTo K n).filter (fun I : (Ideal (𝓞 K))⁰ ↦ (I : Ideal (𝓞 K)).absNorm = k)).card =
      Nat.card {I : Ideal (𝓞 K) // I.absNorm = k} := by
  classical
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr
  refine ⟨fun I ↦ ?_, fun J ↦ ⟨J.val.val, (mem_filter.mp J.property).2⟩, ?_, ?_⟩
  · have nz : I.val ≠ ⊥ := fun h ↦ by
      have : 0 = k := by simpa [h] using I.property
      omega
    let J : (Ideal (𝓞 K))⁰ := ⟨I.val, mem_nonZeroDivisors_iff_ne_zero.mpr nz⟩
    exact ⟨J, mem_filter.mpr ⟨(mem_integralIdealsUpTo K n J).mpr
      (Nat.cast_le.mpr (I.property.trans_le hkn)), I.property⟩⟩
  · intro I
    rfl
  · intro J
    rfl

/-- The positive norm coefficients in mathlib's Dedekind zeta count
exactly the nonzero integral ideals in the real-cutoff model. -/
theorem idealNormCoeff_sum (n : ℕ) :
    ∑ k ∈ Icc 1 n, Nat.card {I : Ideal (𝓞 K) // I.absNorm = k} =
      (integralIdealsUpTo K n).card := by
  classical
  let S := integralIdealsUpTo K n
  let N (I : (Ideal (𝓞 K))⁰) := (I : Ideal (𝓞 K)).absNorm
  have maps (I) (hI : I ∈ S) : N I ∈ Icc 1 n :=
    mem_Icc.mpr ⟨Ideal.absNorm_pos_of_nonZeroDivisors I,
      Nat.cast_le.mp ((mem_integralIdealsUpTo K n I).mp hI)⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
  exact (integralIdealsOfNorm_card K hk1 hkn).symm

/-- The Dirichlet series defining the Dedekind zeta converges absolutely
in its original open half-plane. -/
theorem idealNormCoeff_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun k ↦ (Nat.card {I : Ideal (𝓞 K) // I.absNorm = k} : ℂ)) s := by
  let θ := 1-(Module.finrank ℚ K : ℝ)⁻¹
  have hd : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have ht1 : θ < 1 := sub_lt_self 1 (inv_pos.mpr hd)
  obtain ⟨ρ,A,_,hA,bound⟩ := integralIdealsUpTo_powerSaving K
  apply LSeriesSummable_of_sum_norm_bigO (r := 1) _ zero_le_one hs
  apply IsBigO.of_bound (ρ+A)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have realOne : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  simp only [Complex.norm_natCast, ← Nat.cast_sum, idealNormCoeff_sum, Real.norm_natCast, Real.rpow_one]
  have est := (abs_le.mp (bound n realOne)).2
  have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le realOne ht1.le) hA
  change ((integralIdealsUpTo K n).card : ℝ) - ρ*n ≤ A*(n:ℝ)^θ at est
  linarith

/-- The Dedekind zeta of each fixed number field, with its positive simple
pole subtracted, extends holomorphically to `Re s > 1 - 1/[K:ℚ]`. -/
theorem idealZeta_regularPart :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {s : ℂ | 1-(Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = dedekindZeta K s - (ρ:ℂ)/(s-1) := by
  let θ := 1-(Module.finrank ℚ K : ℝ)⁻¹
  have hd : 1 ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have hd0 := zero_lt_one.trans_le hd
  have ht : 0 ≤ θ := sub_nonneg.mpr ((inv_le_one₀ hd0).mpr hd)
  have ht1 : θ < 1 := sub_lt_self 1 (inv_pos.mpr hd0)
  obtain ⟨ρ,A,hρ,hA,bound⟩ := integralIdealsUpTo_powerSaving K
  let a (k : ℕ) := Nat.card {I : Ideal (𝓞 K) // I.absNorm = k}
  let f (k : ℕ) : ℂ := a k
  let g := f - (ρ : ℂ) • (1 : ℕ → ℂ)
  have hg (n : ℕ) : ∑ k ∈ Icc 1 n, g k =
      (((integralIdealsUpTo K n).card : ℝ) - ρ*n : ℝ) := by
    simp [g, f, a, sum_sub_distrib, ← Nat.cast_sum, idealNormCoeff_sum, mul_comm]
  have growth : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, g k) =O[atTop] fun n ↦ (n : ℝ)^θ := by
    apply IsBigO.of_bound A
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hg, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact bound n (by exact_mod_cast hn)
  have conv {s : ℂ} (hs : 1 < s.re) : LSeriesSummable f s := idealNormCoeff_summable K hs
  let M (s : ℂ) := mellin (fun t : ℝ ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, g k) (-s)
  refine ⟨ρ,hρ,fun s ↦ s*M s + ρ*riemannZeta₀ s,
    (differentiableOn_id.mul (mellinStep_differentiable g ht growth)).add
      ((differentiable_riemannZeta₀.const_mul _).differentiableOn), fun s hs ↦ ?_⟩
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have ones := (LSeriesSummable_one_iff.mpr hs).smul (ρ:ℂ)
  change s*M s + ρ*riemannZeta₀ s = LSeries f s - (ρ:ℂ)/(s-1)
  rw [show M s = _ from mellinStep_eq g s,
    ← LSeries_eq_mul_integral g ht (ht1.trans hs) ((conv hs).sub ones) growth]
  rw [show g = _ from rfl, LSeries_sub (conv hs) ones, LSeries_smul, LSeries_one_eq_riemannZeta hs,
    riemannZeta_eq_inv_sub_add hs1]
  ring

end DimensionGrowth
