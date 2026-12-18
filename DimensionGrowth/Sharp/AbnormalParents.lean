/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldParentHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldInitialFlags
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalHyperplanePoints
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SectionSurfacePoints

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldAbnormalPointCount
public import DimensionGrowth.Sharp.TwoShort
public import DimensionGrowth.Sharp.OffSaving
import Mathlib.Tactic

/-! Exact endpoint. Adapted from SevenfoldAbnormalPointCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven


set_option maxHeartbeats 800000 in
theorem nonlinearCount (K : Type) [Field K] [NumberField K] (r u : ℕ)
    (lo : 1 ≤ r) (cap : r+1 ≤ 3) (dims : r+1+u = 7) {A : ℝ} (hA : 1 ≤ A)
    (cubic : ∀ θ > (0:ℝ), varietyEstimate K (u+1) 3 (· = u) θ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → dimAtMost (singularCone (geometric F)) 6 → 2 ≤ B →
      CardBound (sevenfoldNonlinearParentPoints F u B (A*B^(((r+1:ℕ):ℝ)/8))) (C*B^7) := by
  let η := (1:ℝ)/1000
  have pos : 0 < η := by unfold η; norm_num
  obtain ⟨a,ha,parents⟩ := sevenfold_abnormalParentHeight K r (u+2) cap (by omega) pos
  obtain ⟨d,hd,short⟩ := twoShort K (r+1) (u+2) (by omega) (by omega) (by omega) η pos
  obtain ⟨c,hc,points⟩ := offSaving 9 (by omega : 2 ≤ u) cubic _ pos
  let C := a*A^(8+η)*c
  let D := d*A^(7+η)*c
  refine ⟨C+D,by unfold C D; positivity,?_⟩
  intro F B geo sing hB
  let q := ((r+1:ℕ):ℝ)/8
  let R := A*B^q
  let T := B^((1:ℝ)/100)
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  have qp : 0 ≤ q := by unfold q; positivity
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow unit qp)
  have hT : 1 ≤ T := Real.one_le_rpow unit (by norm_num)
  have tb : T ≤ B := Real.rpow_le_self_of_one_le unit (by norm_num)
  let all := sevenfoldAbnormalParents F u R
  let big := {U ∈ all | T ≤ relMinimum U 2}
  let low := {U ∈ all | relMinimum U 2 ≤ T}
  let part (U : Submodule K (Vec K 9)) := atHeight (sectionOffLinearComponents K (geometric F) (baseSpace U) u) B
  let pts (S : Set (Submodule K (Vec K 9))) := {p | ∃ U ∈ S, p ∈ part U}
  have qlo : 1/4 ≤ q := by
    unfold q; push_cast; have : (1:ℝ) ≤ r := by exact_mod_cast lo
    linarith
  have qhi : q ≤ 3/8 := by
    unfold q; have : ((r+1:ℕ):ℝ) ≤ 3 := by exact_mod_cast cap
    linarith
  have total : q*8+(u:ℝ) = 7 := by
    have eq : ((r+1:ℕ):ℝ) + (u:ℝ) = 7 := by exact_mod_cast dims
    unfold q; linarith
  have high : CardBound (pts big) (C*B^7) := by
    have count : CardBound big (a*R^(8+η)) := (parents F geo.1 geo.2.ne_zero sing R hR).subset
      fun _ h ↦ ⟨h.1.1,h.1.2.1,h.1.2.2.1⟩
    apply (cardBound_of_set_cover count (pts big) (fun U ↦ part U.val)
      (by rintro p ⟨U,h,mem⟩; exact ⟨⟨U,h⟩,mem⟩)
      (by positivity : 0 ≤ c*B^((u:ℝ)+η)/T) (fun U ↦ points _ _ (geo.1.map _)
        U.property.1.1 U.property.1.2.2.2 B hB T hT tb U.property.2)).weaken
    unfold R T
    rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le]
    calc
      _ = C*B^(q*(8+η)+((u:ℝ)+η)-1/100) := by
        rw [Real.rpow_sub bp,Real.rpow_add bp (q*(8+η)) ((u:ℝ)+η)]; unfold C; ring
      _ ≤ _ := by
        rw [← Real.rpow_ofNat B 7]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit
          (by unfold η; linarith)) (by unfold C; positivity)
  have small : CardBound (pts low) (D*B^7) := by
    have count : CardBound low (d*T^18*R^(7+η)) := (short R hR T hT).subset
      fun _ h ↦ ⟨h.1.1,h.1.2.1,h.2⟩
    apply (cardBound_of_set_cover count (pts low) (fun U ↦ part U.val)
      (by rintro p ⟨U,h,mem⟩; exact ⟨⟨U,h⟩,mem⟩)
      (by positivity : 0 ≤ c*B^((u:ℝ)+η)) (fun U ↦ by
        simpa only [div_one] using! points _ _ (geo.1.map _) U.property.1.1
          U.property.1.2.2.2 B hB 1 le_rfl unit (relMinimum_one_le U.val (by decide) (by
            rw [U.property.1.1]; omega)))).weaken
    unfold R T
    rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le,
      ← Real.rpow_ofNat _ 18,← Real.rpow_mul bp.le]
    calc
      _ = D*B^(1/100*18+q*(7+η)+((u:ℝ)+η)) := by
        rw [Real.rpow_add bp (_+q*(7+η)) ((u:ℝ)+η),Real.rpow_add bp (1/100*18) (q*(7+η))]; unfold D; ring
      _ ≤ _ := by
        rw [← Real.rpow_ofNat B 7]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit
          (by unfold η; linarith)) (by unfold D; positivity)
  rw [add_mul]
  apply (high.union small).subset
  rintro p ⟨U,h,mem⟩
  rcases le_total T (relMinimum U 2) with h'|h'
  · exact Or.inl ⟨U,⟨h,h'⟩,mem⟩
  · exact Or.inr ⟨U,⟨h,h'⟩,mem⟩

end DimensionGrowth.SharpSeven
