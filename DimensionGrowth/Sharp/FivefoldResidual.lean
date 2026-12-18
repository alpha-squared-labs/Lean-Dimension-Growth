/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FivefoldSpaces
public import DimensionGrowth.Sharp.CappedFivefold
import Mathlib.Tactic

/-! After removing short planes and short three-spaces, only the
line term survives. This step has no dependence on the induction constant. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpCaps

def Claim.quarticFivefoldResidual : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C > (0:ℝ), ∀ F : Poly K 7, geoForm 4 F →
    ∀ B L : ℝ, 2 ≤ B → 0 < L → ∀ S ⊆ atHeight (hypersurface F) B,
      cap F S 2 L → CardBound S (C*(B^5+L*B^(35/8:ℝ)))

theorem Result.quarticFivefoldResidual : Claim.quarticFivefoldResidual := by
  intro K _ _
  obtain ⟨A,ha,p,hp,planes⟩ := removeFive K 2 (12/25) (63/50)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C,hc,j,hj,spaces⟩ := removeFive K 3 (6/25) (47/25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨M,hm,points⟩ := Result.quarticCappedFivefold K
  refine ⟨A+C+M*(1+p+j),by positivity,?_⟩
  intro F geo B L hb hl S inc cl
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨U,low1,cp⟩ := planes F geo B hb
  obtain ⟨V,low2,cj⟩ := spaces F geo B hb
  let X := atHeight (hypersurface F) B
  let T := S \ (U ∪ V)
  have sub : T ⊆ S := fun _ h ↦ h.1
  have noU : T ⊆ X \ U := fun _ h ↦ ⟨inc h.1,fun m ↦ h.2 (Or.inl m)⟩
  have noV : T ⊆ X \ V := fun _ h ↦ ⟨inc h.1,fun m ↦ h.2 (Or.inr m)⟩
  have upper := points F geo B L (p*B^(63/50:ℝ)) (j*B^(47/25:ℝ)) hb hl
    (by positivity) (by positivity) T (sub.trans inc) (cl.subset sub) (cp.subset noU) (cj.subset noV)
  refine (((low1.union low2).union upper).subset ?_).weaken ?_
  · intro x hx
    by_cases h : x ∈ U ∪ V
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  · have first : B^(63/50:ℝ) * B^(56/15:ℝ) ≤ B^5 := by
      rw [←Real.rpow_add bp,←Real.rpow_ofNat B 5]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    have second : B^(47/25:ℝ) * B^(28/9:ℝ) ≤ B^5 := by
      rw [←Real.rpow_add bp,←Real.rpow_ofNat B 5]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    rw [budget,model,Real.rpow_ofNat B 5]
    have extra : 0 ≤ (A+C+M*(p+j))*(L*B^(35/8:ℝ)) := by positivity
    linear_combination M*p*first + M*j*second + extra

end DimensionGrowth
