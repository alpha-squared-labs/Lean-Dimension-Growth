/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FullMoment
public import DimensionGrowth.Sharp.Numerics
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import Mathlib.Tactic

/-! For the short normal argument the main exponent has slack.
Choose the loss on each quartic section strictly inside this slack. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpCaps

def normalPower (r : ℝ) := 1/r-3/r^3

theorem normalParams {r : ℝ} (hr : 6 ≤ r) :
    0 < normalPower r ∧ normalPower r ≤ 1/r ∧ normalPower r ≤ 1/6 ∧
      normalPower r*(r+2/r) < 1 := by
  have rp : 0 < r := by linarith
  have x := Result.quarticExponents r hr
  have h : normalPower r ≤ 1/r := sub_le_self _ (by positivity)
  exact ⟨x.1,h,h.trans (one_div_le_one_div_of_le (by norm_num) hr),x.2.2.2.1⟩

theorem shortWeight (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 0 < r)
    (p c E τ : ℝ) (hp : 0 ≤ p) (sm : p < r) (hc : 0 < c) (he : 1 ≤ E) (ht : 0 ≤ τ) :
    ∃ A > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ T : Finset (Submodule K (Vec K (r+1))),
      (∀ U ∈ T, finrank K U = r ∧ planeHeight U ≤ E*B^τ) →
      ∑ U ∈ T, (c*B/relMinimum U 1)^p ≤ A*B^(p+τ*((r:ℝ)+1-p/r)) := by
  obtain ⟨C,hC,sum⟩ := exactMoment K r hr p hp sm
  let t := (r:ℝ)+1-p/r
  have ep := zero_lt_one.trans_le he
  refine ⟨c^p*C*E^t,by positivity,?_⟩
  intro B hb T hT
  have bp := zero_lt_one.trans_le hb
  have high := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow hb ht)
  have cost := sum _ high T hT
  rw [add_zero] at cost
  calc
    _ = (c*B)^p * ∑ U ∈ T, ((relMinimum U 1)^p)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hu ↦ ?_
      rw [Real.div_rpow (by positivity) (zero_le_one.trans (relMinimum_one_le U le_rfl
        (by rw [(hT U hu).1]; omega))),div_eq_mul_inv]
    _ ≤ (c*B)^p*(C*(E*B^τ)^t) := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hc.le bp.le,Real.mul_rpow ep.le (by positivity),←Real.rpow_mul bp.le,
        Real.rpow_add bp]
      dsimp [t]
      ring

theorem goodShortNormals (K : Type) [Field K] [NumberField K] (k : ℕ) (hk : 4 ≤ k)
    (E : ℝ) (he : 1 ≤ E) :
    ∃ C > (0:ℝ), ∀ F : Poly K (k+3), geoForm 4 F → ∀ B ≥ (2:ℝ),
      CardBound {x ∈ atHeight (hypersurface F) B | ∃ U : Submodule K (Vec K (k+3)), finrank K U = k+2 ∧
        planeHeight U ≤ E*B^(normalPower ↑(k+2:ℕ)) ∧ ¬SharpPencil.bad F 4 U ∧ x ∈ linearPoints U}
          (C*B^(k+1)) := by
  let r := k+2
  have hr : 6 ≤ (r:ℝ) := by exact_mod_cast (show 6 ≤ r by unfold r; omega)
  have rp : 0 < (r:ℝ) := by linarith
  let τ := normalPower r
  obtain ⟨tp,le,_,spare⟩ := normalParams hr
  let ε := 1-τ*((r:ℝ)+2/r)
  have pos : 0 < ε := sub_pos.mpr spare
  have small : ε ≤ 1 := sub_le_self _ (by positivity)
  let p := (k:ℝ)+ε
  have ep := zero_lt_one.trans_le he
  have dim : (r:ℝ) = (k:ℝ)+2 := by simp [r]
  have sm : p < (r:ℝ) := by unfold p; linarith
  have exponent : p+τ*((r:ℝ)+1-p/r) ≤ (k:ℝ)+1 := by
    have e : (r:ℝ)+1-p/r ≤ r+2/(r:ℝ) := by
      rw [show (r:ℝ)+1-p/r = r+(1-p/r) by ring]
      gcongr
      field_simp
      unfold p
      linarith
    exact (add_le_add_right (mul_le_mul_of_nonneg_left e tp.le) p).trans_eq (by unfold p ε; ring)
  obtain ⟨c,hc,heights⟩ := scaleHeight K r (by unfold r; omega) E he
  obtain ⟨A,ha,total⟩ := shortWeight K r (by unfold r; omega) p c E τ (by unfold p; positivity) sm hc he tp.le
  obtain ⟨_,_,all⟩ := Result.sharpFrameCount K (r+1) r
  obtain ⟨M,hm,lower⟩ := fixedHigherDegreeHypersurfaceBounds_proved K k 4 (by omega) le_rfl ε pos
  refine ⟨M*A,by positivity,?_⟩
  intro F geo B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := E*B^τ
  have high : 1 ≤ R := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo tp.le)
  let X := {U : Submodule K (Vec K (r+1)) |
    finrank K U = r ∧ planeHeight U ≤ R ∧ ¬SharpPencil.bad F 4 U}
  have fin : X.Finite := (all R high).1.subset (fun _ h ↦ ⟨h.1,h.2.1⟩)
  let T := fin.toFinset
  let H (U : Submodule K (Vec K (r+1))) := c*B/relMinimum U 1
  let S := atHeight (hypersurface F) B
  have finite : S.Finite := atHeight_finite _ _
  have cl : cap F S 2 (Real.sqrt S.ncard) := by
    intro U _ _
    rw [Real.sq_sqrt (by positivity)]
    exact ⟨finite.subset Set.inter_subset_left,Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left finite)⟩
  let pts (U) := S ∩ linearPoints U
  have each (U) (hu : U ∈ T) : CardBound (pts U) (M*(H U)^p) := by
    obtain ⟨dimU,size,good⟩ := fin.mem_toFinset.mp hu
    obtain ⟨large,w,ht⟩ := heights B bo U dimU (size.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo le) ep.le))
    exact frameTransfer bp hc F geo S (Set.Subset.refl _) cl cl U dimU (by unfold r; omega) good w ht
      (fun G hG Y sub _ _ ↦ (lower G hG (H U) large).subset sub)
  have cover := sumCover T pts (fun U ↦ M*(H U)^p) each
  refine (cover.subset ?_).weaken ?_
  · rintro x ⟨mem,U,dimU,short,good,hit⟩
    exact ⟨U,fin.mem_toFinset.mpr ⟨dimU,short,good⟩,mem,hit⟩
  rw [←Finset.mul_sum,mul_assoc,←Real.rpow_natCast,Nat.cast_succ]
  exact mul_le_mul_of_nonneg_left ((total B bo T (fun _ hu ↦
    ⟨(fin.mem_toFinset.mp hu).1,(fin.mem_toFinset.mp hu).2.1⟩)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo exponent) ha.le)) hm.le

end DimensionGrowth.SharpCaps
