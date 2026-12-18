/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PolarLineCount
public import DimensionGrowth.Sharp.QuarticSlice
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import Mathlib.Tactic

/-! Bound all short lines in the original coordinates, without a
dimension estimate for the exceptional fibres of a Fano scheme. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpQuartic

theorem lineBudgetReal (K : Type) [Field K] [NumberField K] (n : ℕ) (k : ℝ) (hk : 0 < k) :
    ∃ C > (0:ℝ), ∀ (S : Set (Submodule K (Vec K n))) (D H : ℝ), 1 ≤ D → 0 < H →
      (∀ U ∈ S, finrank K U = 2) →
      (∀ R, 1 ≤ R → R ≤ D → CardBound {U ∈ S | planeHeight U ≤ R} (H*R^(k+1))) →
      ∀ B ≥ (2:ℝ), CardBound (atHeight {p | ∃ U ∈ S, planeHeight U ≤ D ∧ p ∈ linearPoints U} B)
        (C*H*(D^(k+1)+B^2*D^k)) := by
  obtain ⟨a,ha,lines⟩ := lineCount K n
  let c := 2*(2:ℝ)^k⁻¹
  have cp : 0 < c := by unfold c; positivity
  refine ⟨(1+c)*a,by positivity,?_⟩
  intro S D H hd hp ranks count B hb
  have total := count D hd le_rfl
  let T := total.1.toFinset
  have incl (x) : x ∈ T ↔ x ∈ S ∧ planeHeight x ≤ D := total.1.mem_toFinset
  have sum := heightInitialReal k hk hp planeHeight (fun _ ↦ Height.one_le_mulHeight _) S D hd
    count T (fun _ hx ↦ (incl _).mp hx)
  have paid := finiteLineFamily T id ha.le sum (fun U hu ↦ lines U (ranks U ((incl U).mp hu).1) B hb)
  refine (paid.subset ?_).weaken ?_
  · rintro q ⟨⟨U,mem,height,on⟩,small⟩
    exact ⟨⟨U,(incl U).mpr ⟨mem,height⟩,on⟩,small⟩
  · have size : (T.card:ℝ) ≤ H*D^(k+1) := by
      simpa only [T, ←Set.ncard_eq_toFinset_card] using total.2
    have dp := zero_lt_one.trans_le hd
    calc
      _ ≤ a*(H*D^(k+1)+B^2*(c*H*D^k)) :=
        mul_le_mul_of_nonneg_left (add_le_add size le_rfl) ha.le
      _ ≤ _ := by
        linarith only [show 0 ≤ c*a*H*D^(k+1) by positivity,
          show 0 ≤ a*H*(B^2*D^k) by positivity]

def Claim.quarticShortLines : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ), 4 ≤ r → ∀ E ≥ (1:ℝ),
    ∃ C > (0:ℝ), ∀ F : Poly K (r+3), geoForm 4 F → (∀ v ∈ vertex F, v = 0) →
      ∀ B ≥ (2:ℝ), CardBound (atHeight {p | ∃ U ∈ onLines F,
        planeHeight U ≤ E*B^(1-1/((r:ℝ)+2)) ∧ p ∈ linearPoints U} B) (C*B^(r+1))

theorem Result.quarticShortLines : Claim.quarticShortLines := by
  intro K _ _ r hr E he
  let k := (r:ℝ)-81/200
  let α := 1-1/((r:ℝ)+2)
  have rp : (4:ℝ) ≤ r := by exact_mod_cast hr
  have kp : 0 < k := by unfold k; linarith
  have ep := zero_lt_one.trans_le he
  have one : α ≤ 1 := sub_le_self _ (by positivity)
  have ap : 0 ≤ α := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (r:ℝ)+2)).mpr (by linarith))
  have cost : 2+α*k ≤ (r:ℝ)+1 := by
    dsimp only [α,k]
    field_simp
    linarith
  obtain ⟨A,ha,M,hm,lines⟩ := quarticPolarLineCount K r (by omega)
  obtain ⟨c,hc,pay⟩ := lineBudgetReal K (r+3) k kp
  obtain ⟨a,ha',divs⟩ := quarticSmallDivisors K r
  let R := A^2*E
  have high : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) he
  have rf := zero_lt_one.trans_le high
  refine ⟨a*R^(r+1)+c*M*(E^(k+1)+E^k),by positivity,?_⟩
  intro F geo nv B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let D := E*B^α
  have low : 1 ≤ D := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo ap)
  let Y := R*B
  have size : B ≤ Y := le_mul_of_one_le_left bp.le high
  have yp := bp.trans_le size
  have cap : A^2*D ≤ Y := by
    rw [show D = E*B^α from rfl,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le bo one) rf.le
  have upper := pay {U | cleanLine F Y U} D M low hm (fun _ h ↦ h.1.1)
    (fun T ht small ↦ by
      rw [show k+1 = (r:ℝ)+119/200 by unfold k; ring]
      exact lines F geo nv Y T ht ((mul_le_mul_of_nonneg_left small (sq_nonneg A)).trans cap)) B hb
  refine (((divs F geo Y (bo.trans size)).union upper).subset ?_).weaken ?_
  · rintro p ⟨⟨U,mem,short,hit⟩,height⟩
    by_cases clean : cleanLine F Y U
    · exact Or.inr ⟨⟨U,clean,short,hit⟩,height⟩
    have bad : ¬∀ V ∈ linearDivisors F, planeHeight V ≤ Y → ¬U ≤ V := fun h ↦ clean ⟨mem,h⟩
    push Not at bad
    obtain ⟨V,v,small,inc⟩ := bad
    exact Or.inl ⟨⟨V,v,small.trans (le_self_pow₀ (bo.trans size) (by decide)),inc hit⟩,height.trans size⟩
  · have h1 : D^(k+1) ≤ E^(k+1)*B^(r+1) := by
      unfold D
      rw [Real.mul_rpow ep.le (by positivity),←Real.rpow_mul bp.le,←Real.rpow_natCast B (r+1),Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by nlinarith)) (by positivity)
    have h2 : B^2*D^k ≤ E^k*B^(r+1) := by
      unfold D
      rw [Real.mul_rpow ep.le (by positivity),←Real.rpow_mul bp.le,mul_left_comm,
        ←Real.rpow_two B,←Real.rpow_add bp,←Real.rpow_natCast B (r+1),Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo cost) (by positivity)
    unfold Y
    rw [mul_pow]
    linear_combination c*M*h1+c*M*h2

end DimensionGrowth
