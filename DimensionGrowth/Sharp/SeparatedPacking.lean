/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.BoxGrowth
import Mathlib.Tactic

/-! Disjoint small balls in a translate of an arbitrary subspace. -/
@[expose] public noncomputable section
open NumberField Module
namespace DimensionGrowth.SharpNear

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def packConst (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (13:ℝ)^(finrank ℚ K*n)

theorem packPos (K : Type) [Field K] [NumberField K] (n : ℕ) : 0 < packConst K n := by
  unfold packConst
  positivity

theorem packing (U : Submodule K (Vec K n)) {S : Set (Vec K n)} {B R : ℝ}
    (hr : 0 < R) (le : R ≤ B) (box : S ⊆ integralBox K n B)
    (dir : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ U)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ integralBox K n R → x = y) :
    CardBound S (packConst K n*(B/R)^finrank K U) := by
  classical
  let d := finrank ℚ K
  have hd : 0 < d := finrank_pos
  have hb := hr.trans_le le
  let r := R^((d:ℝ)⁻¹)
  let b := B^((d:ℝ)⁻¹)
  have rp : 0 < r := Real.rpow_pos_of_pos hr _
  have bp : 0 < b := Real.rpow_pos_of_pos hb _
  have rb : r ≤ b := Real.rpow_le_rpow hr.le le (by positivity)
  have er : r^d = R := Real.rpow_inv_natCast_pow hr.le hd.ne'
  have eb : b^d = B := Real.rpow_inv_natCast_pow hb.le hd.ne'
  have p := packPos K n
  have finite : S.Finite := (ballFinite (⊤ : Submodule K (Vec K n)) bp.le).subset
    fun x hx ↦ ⟨Submodule.mem_top, (box hx).1,fun i v ↦ le_of_pow_le_pow_left₀ hd.ne' bp.le
      (((box hx).2 i v).trans_eq eb.symm)⟩
  refine ⟨finite,?_⟩
  rcases S.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · rw [empty,Set.ncard_empty,Nat.cast_zero]
    positivity
  let T := ball U (r/2)
  have tp : 0 < T.ncard := Set.ncard_pos (ballFinite U (by positivity : 0 ≤ r/2)) |>.mpr
    ⟨0,U.zero_mem,fun _ ↦ isIntegral_zero,fun i v ↦ by simp; positivity⟩
  let f (xy : Vec K n × Vec K n) := xy.1-a+xy.2
  have small (x) (hx : x ∈ S) i (v : InfinitePlace K) : v (x i) ≤ b :=
    le_of_pow_le_pow_left₀ hd.ne' bp.le (((box hx).2 i v).trans_eq eb.symm)
  have into : ∀ z ∈ S ×ˢ T, f z ∈ ball U (3*b) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    refine ⟨U.add_mem (dir x hx a ha) hy.1, fun i ↦
      (((box hx).1 i).sub ((box ha).1 i)).add (hy.2.1 i),?_⟩
    intro i v
    change v (x i-a i+y i) ≤ _
    exact (v.val.add_le _ _).trans ((add_le_add (v.val.sub_le_add _ _) (hy.2.2 i v)).trans
      ((add_le_add (add_le_add (small x hx i v) (small a ha i v)) le_rfl).trans (by linarith)))
  have inj : Set.InjOn f (S ×ˢ T) := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩ ⟨y,w⟩ ⟨hy,hw⟩ eq
    change x-a+u = y-a+w at eq
    have dif : x-y = w-u := by linear_combination (norm := abel) eq
    have e := sep x hx y hy (by
      rw [dif]
      refine ⟨fun i ↦ (hw.2.1 i).sub (hu.2.1 i),?_⟩
      intro i v
      exact (pow_le_pow_left₀ (apply_nonneg ..) ((v.val.sub_le_add _ _).trans
        ((add_le_add (hw.2.2 i v) (hu.2.2 i v)).trans (by linarith : r/2+r/2 ≤ r))) d).trans_eq er)
    subst y
    exact Prod.ext rfl (add_left_cancel eq)
  let N := ⌈12*b/r⌉₊
  have lower : 12*b ≤ (N:ℝ)*r := (div_le_iff₀ rp).mp (Nat.le_ceil _)
  have np : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have upper : (N:ℝ) ≤ 13*(b/r) := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12*b/r)).le.trans ?_
    field_simp
    linarith
  have count := (Set.ncard_le_ncard_of_injOn f into inj (ballFinite _ (by positivity))).trans
    (ballGrowth U (by positivity) (by positivity : 0 ≤ r/2) N np (by linarith))
  rw [Set.ncard_prod] at count
  have bound := Nat.le_of_mul_le_mul_right count tp
  have rank : finrank K U ≤ n := (Submodule.finrank_le U).trans_eq (finrank_fin_fun K)
  calc
    (S.ncard:ℝ) ≤ (N:ℝ)^(d*finrank K U) := by exact_mod_cast bound
    _ ≤ (13*(b/r))^(d*finrank K U) := pow_le_pow_left₀ (by positivity) upper _
    _ ≤ _ := by
      rw [mul_pow,pow_mul (b/r),div_pow,eb,er]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 13)
        (Nat.mul_le_mul_left d rank)) (by positivity)

end DimensionGrowth.SharpNear
