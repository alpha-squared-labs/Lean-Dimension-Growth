/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ShortLineCount
import Mathlib.Tactic

/-! The short-line contribution in the induction on height. It holds for
every m ≥ 2, but m=4 needs an additional saving beyond this estimate. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth
open SharpQuartic

def shortLineEstimate (k : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m →
    ∃ B₀ ≥ (2:ℝ), ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ F : Poly K (m+2), geoForm (k+2) F →
      ∀ B ≥ B₀, ∀ M ≥ (1:ℝ),
      (∀ R, 2 ≤ R → R ≤ B/2 → CardBound (atHeight (hypersurface F) R) (M*R^m)) →
      ∀ D ≥ (1:ℝ), D ≤ B^(4/5:ℝ) →
        CardBound {U ∈ onLines F | planeHeight U ≤ D} (C*M*D^m) ∧
        CardBound (atHeight {p | ∃ U ∈ onLines F, planeHeight U ≤ D ∧ p ∈ linearPoints U} B)
          (A*M*B^2*D^(m-1))

theorem shortLineEstimate_proved (k : ℕ) : shortLineEstimate k := by
  intro K _ _ m hm
  obtain ⟨E,he,C,hc,short⟩ := shortCount K m k hm
  obtain ⟨a,ha,lines⟩ := lineFamilyBudget K (m+2) (m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at lines
  refine ⟨max 2 ((2*E)^5),le_max_left ..,C,hc,2*a*C,by positivity,?_⟩
  intro F geo B hb M unit points D hd small
  have big := (le_max_left _ _).trans hb
  have late := (le_max_right _ _).trans hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have mp := zero_lt_one.trans_le unit
  have dp := zero_lt_one.trans_le hd
  have bnd : 2*E ≤ B^(1/5:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
    rw [←Real.rpow_mul_natCast bp.le]
    norm_num
    exact late
  have cap : E*D ≤ B/2 := by
    have p := mul_le_mul bnd small dp.le (by positivity)
    rw [← Real.rpow_add bp, show (1/5:ℝ)+4/5 = 1 by norm_num,Real.rpow_one] at p
    linarith
  have count := short F geo (B/2) M unit points
  refine ⟨count D hd cap,?_⟩
  have all := lines (onLines F) D (C*M) hd (by positivity) (fun _ h ↦ h.1)
    (fun R hr le ↦ count R hr ((mul_le_mul_of_nonneg_left le he.le).trans cap)) B big
  have dim : D ≤ B^2 := small.trans (by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num))
  have cost : D^m ≤ B^2*D^(m-1) := by
    calc
      _ = D*D^(m-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ _ := mul_le_mul_of_nonneg_right dim (by positivity)
  exact all.weaken ((mul_le_mul_of_nonneg_left (add_le_add cost le_rfl)
    (by positivity : 0 ≤ a*(C*M))).trans_eq (by ring))

def Claim.quarticThreefoldShort : Prop := shortLineEstimate 2
def Claim.cubicThreefoldShort : Prop := shortLineEstimate 1

theorem Result.quarticThreefoldShort : Claim.quarticThreefoldShort := shortLineEstimate_proved 2
theorem Result.cubicThreefoldShort : Claim.cubicThreefoldShort := shortLineEstimate_proved 1

end DimensionGrowth
