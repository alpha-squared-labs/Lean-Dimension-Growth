/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.IdealZetaThreeFourOne
import TauCeti.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The pole-cleared Dedekind zeta is nonzero on the closed right
half-plane. Consequently the series for all prime powers, with its simple
pole of residue one removed, has continuous boundary values. -/

public noncomputable section
open NumberField Complex Filter Asymptotics
open scoped Topology
namespace DimensionGrowth
variable (K : Type) [Field K] [NumberField K]

private theorem zetaRight_ne_zero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  have bound := idealZeta_threeFourOne K hs s.im
  have eq : (s.re:ℂ)+I*(s.im:ℂ) = s := by rw [mul_comm I, re_add_im]
  intro zero
  simp [eq, zero] at bound
  linarith

private theorem zetaPole_bound :
    (fun x : ℝ ↦ dedekindZeta K x) =O[𝓝[>] 1] (fun x : ℝ ↦ (x-1)⁻¹) := by
  obtain ⟨C, _, bound⟩ := ((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).isBigO_one ℝ).exists_pos
  apply IsBigO.of_bound C
  filter_upwards [bound.bound, self_mem_nhdsWithin] with x h (hx : 1 < x)
  rw [norm_mul, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hx).le,
    norm_one, mul_one] at h
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hx).le), ← div_eq_mul_inv, le_div_iff₀ (sub_pos.mpr hx)]
  linarith only [h]

/-- The analytic continuation of `(s-1) ζ_K(s)` is nonzero throughout
`Re s ≥ 1`, including its positive residue value at one. -/
theorem idealZeta_poleCleared_nonzero :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {s : ℂ | 1-(Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
      (∀ s : ℂ, 1 < s.re → H s = (s-1)*dedekindZeta K s) ∧
      ∀ s : ℂ, 1 ≤ s.re → H s ≠ 0 := by
  obtain ⟨ρ, hρ, G, hG, agree⟩ := idealZeta_regularPart K
  let U := {s : ℂ | 1-(Module.finrank ℚ K : ℝ)⁻¹ < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have interiorRight {s : ℂ} (hs : 1 ≤ s.re) : U ∈ 𝓝 s :=
    hU.mem_nhds ((sub_lt_self 1 (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))).trans_le hs)
  let H (s : ℂ) := (s-1)*G s+ρ
  have hH : DifferentiableOn ℂ H U := ((differentiableOn_id.sub_const 1).mul hG).add_const _
  have eq {s : ℂ} (hs : 1 < s.re) : H s = (s-1)*dedekindZeta K s := by
    have ne : s ≠ 1 := fun h ↦ by simp [h] at hs
    dsimp only [H]
    rw [agree s hs]
    field_simp [sub_ne_zero.mpr ne]
    ring
  refine ⟨H,hH,fun _ hs ↦ eq hs,fun s hs ↦ ?_⟩
  rcases hs.lt_or_eq with right | boundary
  · rw [eq right]
    exact mul_ne_zero (sub_ne_zero.mpr (fun h ↦ by simp [h] at right)) (zetaRight_ne_zero K right)
  rcases eq_or_ne s 1 with rfl | hs1
  · simpa [H] using (Complex.ofReal_ne_zero.mpr hρ.ne')
  let t := s.im
  have split : 1+I*(t:ℂ) = s := by
    apply Complex.ext <;> simp [t, boundary.symm, mul_re, mul_im]
  have ht : t ≠ 0 := fun h ↦ hs1 (by simpa [h] using split.symm)
  let T (z : ℂ) := H z/(z-1)
  have smooth {z : ℂ} (hz : 1 ≤ z.re) (nz : z ≠ 1) : DifferentiableAt ℂ T z :=
    (hH.differentiableAt (interiorRight hz)).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr nz)
  have original {z : ℂ} (hz : 1 < z.re) : T z = dedekindZeta K z := by
    have nz : z ≠ 1 := fun h ↦ by simp [h] at hz
    exact (congrArg (·/(z-1)) (eq hz)).trans (mul_div_cancel_left₀ _ (sub_ne_zero.mpr nz))
  have nz2 : 1+2*I*(t:ℂ) ≠ 1 := by
    intro h
    have e := congrArg Complex.im h
    simp [mul_im] at e
    exact ht (by linarith)
  have nzT : T (1+I*t) ≠ 0 := TauCeti.LSeries.ne_zero_of_threeFourOne (f₀ := dedekindZeta K)
    (f₂ := T) (by
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
      rw [original (z := σ+I*t) (by simpa [mul_re] using hσ),
        original (z := σ+2*I*t) (by simpa [mul_re] using hσ)]
      exact idealZeta_threeFourOne K hσ t)
    (zetaPole_bound K) (split ▸ (smooth hs hs1).restrictScalars ℝ)
    ((smooth (z := 1+2*I*t) (by simp [mul_re]) nz2).continuousAt)
  rw [split] at nzT
  exact fun h ↦ nzT (by simp [T,h])

/-- The von Mangoldt Dirichlet series of the field minus `1/(s-1)`
extends continuously to `Re s ≥ 1`. -/
theorem idealMangoldt_boundary :
    ∃ G : ℂ → ℂ, ContinuousOn G {s : ℂ | 1 ≤ s.re} ∧
      Set.EqOn G (fun s : ℂ ↦ LSeries (fun n ↦ (idealMangoldtCoeff K n : ℂ)) s - 1/(s-1))
        {s : ℂ | 1 < s.re} := by
  obtain ⟨H,hH,agree,nonzero⟩ := idealZeta_poleCleared_nonzero K
  have sub : {s : ℂ | 1 ≤ s.re} ⊆ {s : ℂ | 1-(Module.finrank ℚ K : ℝ)⁻¹ < s.re} := fun _ hs ↦
    (sub_lt_self (1:ℝ) (inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))))).trans_le hs
  refine ⟨fun s ↦ -(deriv H s / H s),
    (((hH.deriv (isOpen_lt continuous_const continuous_re)).continuousOn.mono sub).div
      (hH.continuousOn.mono sub) nonzero).neg, fun s (hs : 1 < s.re) ↦ ?_⟩
  have near : H =ᶠ[𝓝 s] fun z ↦ (z-1)*dedekindZeta K z :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hs) (fun z hz ↦ agree z hz)
  have hd := ((((hasDerivAt_id s).sub_const 1).mul (idealZeta_hasDerivAt_mangoldt K hs)).congr_of_eventuallyEq near).deriv
  have nz : s ≠ 1 := fun h ↦ by simp [h] at hs
  dsimp only
  rw [hd, agree s hs]
  dsimp only [id_eq]
  field_simp [sub_ne_zero.mpr nz, zetaRight_ne_zero K hs]
  ring

end DimensionGrowth
