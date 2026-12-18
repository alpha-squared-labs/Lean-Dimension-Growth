/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FivefoldResidual
public import DimensionGrowth.Sharp.Fourfold
public import DimensionGrowth.Sharp.Threefold
import Mathlib.Tactic

/-! Choose the short line cutoff before the height induction. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpQuartic SharpCaps

def Claim.quarticFivefold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], sharpHypersurfaceAt K 5 4

theorem Result.quarticFivefold : Claim.quarticFivefold := by
  intro K _ _
  obtain ⟨B₀,h₀,_,_,A,ha,short⟩ := Result.quarticThreefoldShort K 5 (by decide)
  obtain ⟨C,_,long⟩ := Result.quarticFivefoldResidual K
  obtain ⟨c,one,linear⟩ := linearSpacePoint_height_count K 7 1
  have cp := zero_lt_one.trans_le one
  let t := (1+2*A)⁻¹
  have tp : 0 < t := by unfold t; positivity
  have to1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have cost : A*t^4 ≤ 1/2 := by
    have eq : (1+2*A)*t = 1 := mul_inv_cancel₀ (by positivity)
    have sq : t^4 ≤ t := pow_le_of_le_one tp.le to1 (by decide)
    nlinarith
  let E := 2*c/t
  have e1 : 1 ≤ E := (le_div_iff₀ tp).mpr (by linarith)
  have ep := zero_lt_one.trans_le e1
  let T := max B₀ (t⁻¹^2)
  refine sharpBootstrap (T:=T) (C:=C*(1+E)) (h₀.trans (le_max_left ..)) ?_
  intro F geo B hB M hM prior
  have start := (le_max_left _ _).trans hB
  have hb := h₀.trans start
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have mp := zero_lt_one.trans_le hM
  let D := t*B^(3/4:ℝ)
  have hd : 1 ≤ D := by
    rw [show D = t*B^(3/4:ℝ) from rfl,mul_comm t]
    apply (inv_le_iff_one_le_mul₀ tp).mp
    rw [←Real.sqrt_sq (inv_nonneg.mpr tp.le)]
    refine (Real.sqrt_le_sqrt ((le_max_right _ _).trans hB)).trans ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
  have cutoff : D ≤ B^(4/5:ℝ) := (mul_le_of_le_one_left (by positivity) to1).trans
    (Real.rpow_le_rpow_of_exponent_le bo (by norm_num))
  have low := (short F geo B start M hM prior D hd cutoff).2
  let S := atHeight (hypersurface F ∩ offShort F D) B
  have cl : cap F S 2 (E*B^(5/8:ℝ)) := by
    intro U dim van
    by_cases small : planeHeight U ≤ D
    · have empty : S ∩ linearPoints U = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun _ h ↦ h.1.1.2 U ⟨dim,van⟩ small h.2
      rw [empty]
      exact ⟨Set.finite_empty,by simp; positivity⟩
    refine ((linear U dim B bo).subset ?_).weaken ?_
    · exact fun _ h ↦ ⟨h.2,h.1.2⟩
    have dp := zero_lt_one.trans_le hd
    have div : B^2/D = B^(5/4:ℝ)/t := by
      dsimp only [D]
      rw [show B^2/(t*B^(3/4:ℝ)) = (B^2/B^(3/4:ℝ))/t by ring,←Real.rpow_two B,←Real.rpow_sub bp]
      norm_num
    have big : B ≤ B^(5/4:ℝ)/t :=
      (Real.self_le_rpow_of_one_le bo (by norm_num)).trans (le_div_self (by positivity) tp to1)
    have v : B^(1+1)/planeHeight U ≤ B^(5/4:ℝ)/t :=
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ B^2) dp (le_of_not_ge small)).trans_eq div
    rw [pow_one,mul_pow,←Real.rpow_mul_natCast bp.le,
      show (5/8:ℝ)*↑(2:ℕ) = 5/4 by norm_num]
    exact (mul_le_mul_of_nonneg_left (add_le_add big v) cp.le).trans
      ((show c*(B^(5/4:ℝ)/t+B^(5/4:ℝ)/t) = E*B^(5/4:ℝ) by dsimp [E]; ring).trans_le
        (mul_le_mul_of_nonneg_right (le_self_pow₀ e1 (by decide)) (by positivity)))
  have rest := long F geo B (E*B^(5/8:ℝ)) hb (by positivity) S (fun _ h ↦ ⟨h.1.1,h.2⟩) cl
  have v : E*B^(5/8:ℝ)*B^(35/8:ℝ) = E*B^5 := by
    rw [mul_assoc,←Real.rpow_add bp,←Real.rpow_ofNat B 5]
    norm_num
  have sq : D^4 = t^4*B^3 := by
    rw [show D = t*B^(3/4:ℝ) from rfl,mul_pow,←Real.rpow_mul_natCast bp.le,
      show (3/4:ℝ)*↑(4:ℕ) = 3 by norm_num,Real.rpow_ofNat B 3]
  refine ((rest.union low).subset ?_).weaken ?_
  · rintro p ⟨van,ht⟩
    by_cases free : p ∈ offShort F D
    · exact Or.inl ⟨⟨van,free⟩,ht⟩
    change ¬ ∀ V ∈ onLines F, planeHeight V ≤ D → p ∉ linearPoints V at free
    push Not at free
    exact Or.inr ⟨free,ht⟩
  · rw [v,show 5-1 = (4:ℕ) by decide,sq]
    linear_combination M*B^5*cost

def Claim.quarticThroughFive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ), varietyEstimate K N 4 (· ≤ 5) 0

theorem Result.quarticThroughFive : Claim.quarticThroughFive := by
  intro K _ _ N
  exact ((Result.quarticThroughFour K N).union
    (sharpTransferAt K N 5 4 (by decide) (Result.quarticFivefold K))).monoFamily (by intro d hd; omega)

end DimensionGrowth
