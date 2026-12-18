/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ThreefoldResidual
public import DimensionGrowth.Sharp.QuarticShort
public import DimensionGrowth.Sharp.Surfaces
import Mathlib.Tactic

/-! The quartic threefold endpoint. Choose the short-line cutoff before
starting the height induction, independently of the equation. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpQuartic

theorem sharpBootstrap {K : Type} [Field K] [NumberField K] {m δ : ℕ} {T C : ℝ}
    (_ht : 2 ≤ T) (step : ∀ F : Poly K (m+2), geoForm δ F → ∀ B ≥ T, ∀ M ≥ (1:ℝ),
      (∀ R, 2 ≤ R → R ≤ B/2 → CardBound (atHeight (hypersurface F) R) (M*R^m)) →
      CardBound (atHeight (hypersurface F) B) ((C+M/2)*B^m)) : sharpHypersurfaceAt K m δ := by
  let S := atHeight (Set.univ : Set (Point K (m+2))) T
  let M := max (max 1 (2*C)) (S.ncard:ℝ)
  have one : 1 ≤ M := (le_max_left ..).trans (le_max_left ..)
  have large : 2*C ≤ M := (le_max_right ..).trans (le_max_left ..)
  have small : (S.ncard:ℝ) ≤ M := le_max_right ..
  refine ⟨M,zero_lt_one.trans_le one,?_⟩
  intro F geo B hB
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ) < 2)
  induction j generalizing B with
  | zero => rw [pow_zero] at hj; linarith
  | succ j ih =>
    have bo : 1 ≤ B := by linarith
    have bp := zero_lt_one.trans_le bo
    by_cases first : B ≤ T
    · have sub : atHeight (hypersurface F) B ⊆ S := fun _ h ↦ ⟨Set.mem_univ _,h.2.trans first⟩
      exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr (Set.ncard_le_ncard sub (atHeight_finite _ _))).trans
        (small.trans (le_mul_of_one_le_right (zero_le_one.trans one) (one_le_pow₀ bo)))⟩
    refine (step F geo B (le_of_not_ge first) M one ?_).weaken
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    intro R hr short
    apply ih R hr
    rw [pow_succ] at hj
    linarith

def Claim.quarticThreefold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sharpHypersurfaceAt K 3 4

theorem Result.quarticThreefold : Claim.quarticThreefold := by
  intro K _ _
  obtain ⟨B₀,h₀,_,_,A,ha,short⟩ := Result.quarticThreefoldShort K 3 (by decide)
  obtain ⟨C,hc,long⟩ := Result.quarticThreefoldResidual K
  let t := (1+2*A)⁻¹
  have tp : 0 < t := by unfold t; positivity
  have to1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have cost : A*t^2 ≤ 1/2 := by
    have eq : (1+2*A)*t = 1 := mul_inv_cancel₀ (by positivity)
    have sq : t^2 ≤ t := by nlinarith
    nlinarith
  let T := max B₀ (t⁻¹^2)
  refine sharpBootstrap (T:=T) (C:=C*(1+(Real.sqrt t)⁻¹)) (h₀.trans (le_max_left ..)) ?_
  intro F geo B hB M hM prior
  have start := (le_max_left _ _).trans hB
  have hb := h₀.trans start
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have mp := zero_lt_one.trans_le hM
  let D := t*B^(1/2:ℝ)
  have hd : 1 ≤ D := by
    rw [show D = t*Real.sqrt B by rw [Real.sqrt_eq_rpow],mul_comm t]
    apply (inv_le_iff_one_le_mul₀ tp).mp
    rw [←Real.sqrt_sq (inv_nonneg.mpr tp.le)]
    exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hB)
  have cap : D ≤ B^(4/5:ℝ) := (mul_le_of_le_one_left (by positivity) to1).trans
    (Real.rpow_le_rpow_of_exponent_le bo (by norm_num))
  have low := (short F geo B start M hM prior D hd cap).2
  have rest := long F geo B hb D hd
  have root : Real.sqrt D = Real.sqrt t * B^(1/4:ℝ) := by
    rw [show D = t*B^(1/2:ℝ) from rfl,Real.sqrt_mul tp.le,Real.sqrt_eq_rpow (B^(1/2:ℝ)),
      ←Real.rpow_mul bp.le,show (1/2:ℝ)*(1/2) = 1/4 by norm_num]
  have v : B^(13/4:ℝ)/Real.sqrt D = (Real.sqrt t)⁻¹*B^3 := by
    rw [root,div_eq_iff (by positivity)]
    have p : B^(13/4:ℝ) = B^3*B^(1/4:ℝ) := by
      rw [←Real.rpow_ofNat B 3,←Real.rpow_add bp]; norm_num
    rw [p]
    field_simp
  have sq : D^2 = t^2*B := by
    rw [show D = t*B^(1/2:ℝ) from rfl,mul_pow,←Real.rpow_mul_natCast bp.le,
      show (1/2:ℝ)*↑(2:ℕ) = 1 by norm_num,Real.rpow_one]
  refine ((rest.union low).subset ?_).weaken ?_
  · rintro p ⟨van,ht⟩
    by_cases free : p ∈ offShort F D
    · exact Or.inl ⟨⟨van,free⟩,ht⟩
    change ¬ ∀ V ∈ onLines F, planeHeight V ≤ D → p ∉ linearPoints V at free
    push Not at free
    exact Or.inr ⟨free,ht⟩
  · rw [v,show 3-1 = (2:ℕ) by decide,sq]
    linear_combination M*B^3*cost

def Claim.quarticThroughThree : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), varietyEstimate K N 4 (· ≤ 3) 0

theorem Result.quarticThroughThree : Claim.quarticThroughThree := by
  intro K _ _ N
  exact ((sharpThroughTwo K N 4 (by decide)).union
    (sharpTransferAt K N 3 4 (by decide) (Result.quarticThreefold K))).monoFamily (by intro d hd; omega)

end DimensionGrowth
