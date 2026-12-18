/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ShortVectorIncidence
import Mathlib.Tactic

/-! The incidence estimate gives an exact moment all the way to half the rank. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpCaps

def Claim.sharpHyperplaneMoment : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ), 1 ≤ r →
    ∀ p : ℝ, 0 < p → 2*p ≤ (r:ℝ) → ∃ C > (0:ℝ), ∀ D ≥ (1:ℝ),
    ∀ T : Finset (Submodule K (Vec K (r+1))), (∀ U ∈ T, finrank K U = r ∧ planeHeight U ≤ D) →
    ∑ U ∈ T, ((relMinimum U 1)^p)⁻¹ ≤ C*D^((r:ℝ)+1-p/r)

theorem Result.sharpHyperplaneMoment : Claim.sharpHyperplaneMoment := by
  intro K _ _ r hr p hp top
  obtain ⟨a,ha,count⟩ := incidence K r hr
  obtain ⟨b,hb,all⟩ := Result.sharpFrameCount K (r+1) r
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr
  refine ⟨4*a+b,by positivity,?_⟩
  intro D hd T hT
  have dp := zero_lt_one.trans_le hd
  let S := {U : Submodule K (Vec K (r+1)) | finrank K U = r ∧ planeHeight U ≤ D}
  let h (U : Submodule K (Vec K (r+1))) := (max 1 (relMinimum U 1))^p
  have one (U) : 1 ≤ h U := Real.one_le_rpow (le_max_left ..) hp.le
  have equal (U) (hu : U ∈ S) : h U = (relMinimum U 1)^p := by
    dsimp only [h]
    rw [max_eq_right (relMinimum_one_le U le_rfl (hr.trans_eq hu.1.symm))]
  let X := D^(p/(r:ℝ))
  have hx : 1 ≤ X := Real.one_le_rpow hd (by positivity)
  have xp := zero_lt_one.trans_le hx
  let H := a*D^r*X^((r:ℝ)/p-2)
  have Hpos : 0 < H := by dsimp [H]; positivity
  have low (t : ℝ) (ht : 1 ≤ t) (small : t ≤ X) :
      CardBound {U ∈ S | h U ≤ t} (H*t^(1+1)) := by
    have tp := zero_lt_one.trans_le ht
    refine ((count D hd (t^p⁻¹) (Real.one_le_rpow ht (by positivity))).subset ?_).weaken ?_
    · rintro U ⟨mem,le⟩
      refine ⟨mem.1,mem.2,?_⟩
      rw [equal U mem] at le
      exact (Real.le_rpow_inv_iff_of_pos (zero_le_one.trans
        (relMinimum_one_le U le_rfl (hr.trans_eq mem.1.symm))) tp.le hp).mpr le
    · rw [←Real.rpow_mul_natCast tp.le,inv_mul_eq_div]
      have ge : 0 ≤ (r:ℝ)/p-2 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr top)
      have eq : t^((r:ℝ)/p) = t^((r:ℝ)/p-2)*t^(1+1) := by
        rw [←Real.rpow_two t,←Real.rpow_add tp,sub_add_cancel]
      rw [eq,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow tp.le small ge) (by positivity)) (by positivity)
  let A := T.filter fun U ↦ h U ≤ X
  let B := T.filter fun U ↦ ¬h U ≤ X
  have first := heightInitial 1 le_rfl Hpos h one S X hx low A
    (fun U hu ↦ ⟨hT U (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩)
  have num : (B.card:ℝ) ≤ b*D^(r+1) := by
    have sub : (B : Set _) ⊆ S := fun U h ↦ hT U (Finset.mem_filter.mp h).1
    simpa only [Set.ncard_coe_finset] using ((all D hd).subset sub).2
  have rest : ∑ U ∈ B, (h U)⁻¹ ≤ b*D^(r+1)*X⁻¹ := calc
    _ ≤ ∑ _U ∈ B, X⁻¹ := Finset.sum_le_sum fun _ hu ↦ inv_anti₀ xp (le_of_not_ge (Finset.mem_filter.mp hu).2)
    _ = (B.card:ℝ)*X⁻¹ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right num (by positivity)
  have split : (∑ U ∈ A,(h U)⁻¹)+(∑ U ∈ B,(h U)⁻¹) = ∑ U ∈ T, (h U)⁻¹ :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have e1 : 4*H*X^1 = 4*a*D^((r:ℝ)+1-p/r) := by
    rw [pow_one,show H = a*D^r*X^((r:ℝ)/p-2) from rfl,mul_assoc 4,
      mul_assoc (a*D^r),←Real.rpow_add_one xp.ne']
    dsimp only [X]
    rw [← Real.rpow_mul dp.le,show p/(r:ℝ)*((r:ℝ)/p-2+1) = 1-p/r by field_simp; ring,
      ←Real.rpow_natCast D r,mul_assoc a,←Real.rpow_add dp,add_sub_assoc,←mul_assoc]
  have e2 : b*D^(r+1)*X⁻¹ = b*D^((r:ℝ)+1-p/r) := by
    rw [←Real.rpow_natCast D (r+1),Nat.cast_succ,Real.rpow_sub dp,div_eq_mul_inv (D^_),mul_assoc]
  rw [add_mul,←e1,←e2]
  exact (le_of_eq (Finset.sum_congr rfl (fun U hu ↦
    congrArg Inv.inv (equal U (hT U hu)).symm))).trans (split.symm.trans_le (add_le_add first rest))

end DimensionGrowth
