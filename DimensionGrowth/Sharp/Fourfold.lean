/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ShortSpaces
public import DimensionGrowth.Sharp.Threefold
import Mathlib.Tactic

/-! Uniform dimension growth for all integral quartics through dimension four. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpCaps

def Claim.quarticFourfold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sharpHypersurfaceAt K 4 4

theorem Result.quarticFourfold : Claim.quarticFourfold := by
  intro K _ _
  obtain ⟨A,ha,l,hl,lines⟩ := removeLow K 1 (65/100) (675/1000) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C,hc,p,hp,planes⟩ := removeLow K 2 (32/100) (134/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨M,hm,points⟩ := Result.quarticCappedFourfold K
  refine ⟨A+C+M*(1+l+p),by positivity,?_⟩
  intro F geo B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨U,low1,cl⟩ := lines F geo B hb
  obtain ⟨V,low2,cp⟩ := planes F geo B hb
  let X := atHeight (hypersurface F) B
  let S := X \ (U ∪ V)
  have inc : S ⊆ X := fun _ h ↦ h.1
  have noU : S ⊆ X \ U := fun _ h ↦ ⟨h.1,fun m ↦ h.2 (Or.inl m)⟩
  have noV : S ⊆ X \ V := fun _ h ↦ ⟨h.1,fun m ↦ h.2 (Or.inr m)⟩
  have upper := points F geo B (l*B^(675/1000:ℝ)) (p*B^(134/100:ℝ)) hb
    (by positivity) (by positivity) S inc (cl.subset noU) (cp.subset noV)
  refine (((low1.union low2).union upper).subset ?_).weaken ?_
  · intro x hx
    by_cases h : x ∈ U ∪ V
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  · have first : B^(675/1000:ℝ) * B^(331/100:ℝ) ≤ B^4 := by
      rw [←Real.rpow_add bp,←Real.rpow_ofNat B 4]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    have second : B^(134/100:ℝ) * B^(265/100:ℝ) ≤ B^4 := by
      rw [←Real.rpow_add bp,←Real.rpow_ofNat B 4]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    rw [model,Real.rpow_ofNat B 4]
    linear_combination M*l*first + M*p*second

def Claim.quarticThroughFour : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), varietyEstimate K N 4 (· ≤ 4) 0

theorem Result.quarticThroughFour : Claim.quarticThroughFour := by
  intro K _ _ N
  exact ((Result.quarticThroughThree K N).union
    (sharpTransferAt K N 4 4 (by decide) (Result.quarticFourfold K))).monoFamily (by intro d hd; omega)

end DimensionGrowth
