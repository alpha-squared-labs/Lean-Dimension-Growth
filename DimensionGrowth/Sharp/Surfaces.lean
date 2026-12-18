/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.SurfaceOffLines
public import DimensionGrowth.Sharp.Transfer
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import Mathlib.Tactic

/-! All surfaces, including ruled surfaces, in the original coordinates. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

theorem sharpSurfaceHypersurface (K : Type) [Field K] [NumberField K] (δ : ℕ) (hd : 4 ≤ δ) :
    sharpHypersurfaceAt K 2 δ := by
  obtain ⟨M,hm,C,hc,count⟩ := Result.sharpSurfaceOffLines K δ hd
  obtain ⟨A,ha,recips⟩ := surfaceReciprocals K δ (by omega)
  obtain ⟨L,hl,lines⟩ := lineCount K 4
  refine ⟨C+L*(M+A),by positivity,?_⟩
  intro F geo B big
  have unit : 1 ≤ B := by linarith
  obtain ⟨T,incl,size,off⟩ := count F geo B big
  have on := finiteSurfaceLines_pointCount F T incl B L A hl.le (recips F geo T incl)
    (fun W hW ↦ lines W hW.1 B big)
  have s : (T.card:ℝ) ≤ M*B^2 := size.trans (by
    rw [← Real.rpow_two B]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by norm_num)) hm.le)
  have onBound := on.weaken (show L*((T.card:ℝ)+B^2*A) ≤ (L*(M+A))*B^2 by
    apply (mul_le_mul_of_nonneg_left (add_le_add s le_rfl) hl.le).trans_eq
    ring)
  have offBound := off.weaken (show C*B^(7/4:ℝ) ≤ C*B^2 by
    rw [← Real.rpow_two B]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by norm_num)) hc.le)
  rw [add_mul]
  refine (offBound.union onBound).subset ?_
  intro p hp
  by_cases h : ∀ U ∈ T, p ∉ linearPoints U
  · exact Or.inl ⟨hp,h⟩
  · push Not at h
    exact Or.inr ⟨h,hp.2⟩

def Claim.sharpSurface : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N δ : ℕ), 3 ≤ δ →
    ∃ C > (0:ℝ), ∀ I : Ideal (Poly K (N+1)), IsProjectiveIdeal I → DimDegree I 2 δ →
      ∀ B ≥ (2:ℝ), CardBound (atHeight (idealPoints I) B) (C * B^2)

theorem sharpThroughTwo (K : Type) [Field K] [NumberField K] (N δ : ℕ) (hd : 3 ≤ δ) :
    varietyEstimate K N δ (· ≤ 2) 0 := by
  by_cases three : δ=3
  · subst δ; exact sharpCubicThroughTwo K N
  have surf := sharpTransferAt K N 2 δ (by omega) (sharpSurfaceHypersurface K δ (by omega))
  exact ((Result.sharpBase K N δ (by omega)).union surf).monoFamily (by intro d h; omega)

theorem Result.sharpSurface : Claim.sharpSurface := by
  intro K _ _ N δ hd
  obtain ⟨C,hC,points⟩ := sharpThroughTwo K N δ hd
  refine ⟨C,hC,fun I prime deg B hb ↦ ?_⟩
  simpa using points I 2 prime deg le_rfl B hb

end DimensionGrowth
