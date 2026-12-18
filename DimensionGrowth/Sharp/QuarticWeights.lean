/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticNegative
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionCoverMoment
import Mathlib.Tactic

/-! Sum the quartic restriction heights with both lattice parameters
varying. One can use a common larger frame constant for all weights. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth

def Claim.quarticWeightedMoment : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (A t α ε : ℝ),
    1 ≤ A → 0 < t → 0 < α → α ≤ 1/8 → t + 4*α ≤ 4 → 0 < ε →
    ∃ C a : ℝ, 0 < C ∧ 2 ≤ a ∧ ∀ (F : Poly K (m+1)) (B R : ℝ),
      F.IsHomogeneous 4 → F ≠ 0 → 1 ≤ B → coeffHeight F ≤ B^A → 1 ≤ R → R ≤ A*B →
      ∀ S : Finset (Submodule K (Vec K (m+1))),
      (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ R) →
      ∀ h : Submodule K (Vec K (m+1)) → ℝ, (∀ U ∈ S, fibreHeight F U a ≤ h U) →
      ∑ U ∈ S, (B/relMinimum U 1)^t * (h U)^(-α) ≤
        C*B^(t+ε)*R^((m:ℝ)+(1-(t+4*α)/4))

theorem Result.quarticWeightedMoment : Claim.quarticWeightedMoment := by
  classical
  intro K _ _ m A t α ε hA pt hα small budget hε
  let p := 1-(t+4*α)/4
  have pp : 0 ≤ p := by unfold p; linarith
  let θ := ε/3
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨c,hc,a,ha,moment⟩ := Result.quarticNegativeMoment K m A α θ hA hα small hθ
  obtain ⟨M,hM,minima⟩ := firstMinimum_pow_le_planeHeight K (m+1)
  let l := 1/(θ*Real.log 2)+1
  let k := l*(M*A)^θ
  let v := c*M^p
  have pk : 0 < k := by dsimp only [k,l]; positivity
  have pv : 0 < v := by dsimp only [v]; positivity
  refine ⟨k^2*v, a, by positivity, ha, ?_⟩
  intro F B R hom nf hB coeff hR cutoff S members
  let h (U : Submodule K (Vec K (m+1))) := fibreHeight F U a
  have dominates : dominatesSectionShears F a h := fibreHeight_dominatesShears F ha
  have pb := zero_lt_one.trans_le hB
  have pr := zero_lt_one.trans_le hR
  let H := M*R
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hM hR
  have heights (U) (hU : U ∈ S) : 1 ≤ relMinimum U 1 ∧ (relMinimum U 1)^4 ≤ H := by
    obtain ⟨rank, ht⟩ := members U hU
    have unit := relMinimum_one_le U (by decide : 1 ≤ 1) (by omega)
    have bound := minima U (by omega)
    rw [rank] at bound
    exact ⟨unit, bound.trans (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hM))⟩
  obtain ⟨b, low, high⟩ := exists_nat_pow_near hH (by norm_num : (1:ℝ) < 2)
  choose level lo hi using fun x : ℝ ↦ exists_nat_pow_near (le_max_left 1 x) (by norm_num : (1:ℝ) < 2)
  let idx (U : Submodule K (Vec K (m+1))) := (level (planeHeight U), level (relMinimum U 1))
  let range := Finset.range (b+1)
  let bins := range ×ˢ range
  let layer (j : ℕ × ℕ) := S.filter (fun U ↦ idx U = j)
  let W := v*B^(t+θ)*R^((m:ℝ)+p)
  let f (U : Submodule K (Vec K (m+1))) := (B/relMinimum U 1)^t * (h U)^(-α)
  have wpos : 0 ≤ W := by dsimp only [W]; positivity
  have within {x : ℝ} (unit : 1 ≤ x) (le : x ≤ H) : level x ∈ range := by
    apply Finset.mem_range.mpr
    by_contra! big
    exact high.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) big).trans ((lo x).trans
      ((max_eq_right unit).le.trans le)))
  have index (U) (hU : U ∈ S) : idx U ∈ bins := by
    obtain ⟨unit, size⟩ := heights U hU
    exact Finset.mem_product.mpr ⟨within (Height.one_le_mulHeight _)
      ((members U hU).2.trans (le_mul_of_one_le_left pr.le hM)), within unit
      ((le_self_pow₀ unit (by decide : 4 ≠ 0)).trans size)⟩
  have per (j : ℕ × ℕ) (_ : j ∈ bins) : ∑ U ∈ layer j, f U ≤ W := by
    rcases (layer j).eq_empty_or_nonempty with empty | ⟨u, hu⟩
    · simpa only [empty, Finset.sum_empty] using wpos
    let D := (2:ℝ)^j.1
    let J := (2:ℝ)^j.2
    have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
    have hJ : 1 ≤ J := one_le_pow₀ (by norm_num)
    have pj := zero_lt_one.trans_le hJ
    have member (U) (mem : U ∈ layer j) : U ∈ sectionWindow K (m+1) D J := by
      obtain ⟨hs, hit⟩ := Finset.mem_filter.mp mem
      obtain ⟨rank, _⟩ := members U hs
      have hd : level (planeHeight U) = j.1 := congrArg Prod.fst hit
      have hj : level (relMinimum U 1) = j.2 := congrArg Prod.snd hit
      have unit : 1 ≤ planeHeight U := Height.one_le_mulHeight _
      have um := (heights U hs).1
      exact ⟨rank, by simpa only [idx, max_eq_right unit, hd, D] using lo (planeHeight U),
        by simpa only [idx, max_eq_right unit, hd, D, pow_succ'] using (hi (planeHeight U)).le,
        by simpa only [idx, max_eq_right um, hj, J] using lo (relMinimum U 1),
        by simpa only [idx, max_eq_right um, hj, J, pow_succ'] using (hi (relMinimum U 1)).le⟩
    have inu := (Finset.mem_filter.mp hu).1
    have cap := (member u hu).2.1.trans (members u inu).2
    have width := (pow_le_pow_left₀ pj.le (member u hu).2.2.2.1 4).trans (heights u inu).2
    obtain ⟨finite, bound⟩ := moment F B D J hom nf hB coeff hJ hD (cap.trans cutoff)
    rw [finsum_mem_eq_finite_toFinset_sum _ finite] at bound
    have weight : ∑ U ∈ layer j, (h U)^(-α) ≤ c*B^θ*D^m*J^(4-4*α) := calc
      _ ≤ ∑ U ∈ finite.toFinset, (h U)^(-α) := Finset.sum_le_sum_of_subset_of_nonneg
        (fun U hu ↦ finite.mem_toFinset.mpr (member U hu))
        (fun U hu _ ↦ Real.rpow_nonneg (dominates U (finite.mem_toFinset.mp hu).1).1.le _)
      _ ≤ c*B^θ*D^m*J^(4-4*α) := bound

    have scale : (B/J)^t*(D^m*J^(4-4*α)) ≤ M^p*B^t*R^((m:ℝ)+p) := calc
      _ = B^t*D^m*(J^4)^p := by
        rw [Real.div_rpow pb.le pj.le,←Real.rpow_natCast_mul pj.le,
          show (↑(4:ℕ):ℝ)*p = 4-4*α-t by dsimp only [p]; norm_num; ring,
          Real.rpow_sub pj (4-4*α) t]
        ring
      _ ≤ B^t*R^m*(M*R)^p := by
        have ww := Real.rpow_le_rpow (by positivity) width pp
        gcongr
      _ = _ := by rw [Real.mul_rpow (by positivity) pr.le,Real.rpow_add pr,Real.rpow_natCast]; ring
    calc
      _ ≤ ∑ U ∈ layer j, (B/J)^t * (h U)^(-α) := by
        apply Finset.sum_le_sum
        intro U mem
        have bin := member U mem
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg pb.le
          (pj.trans_le bin.2.2.2.1).le) (div_le_div_of_nonneg_left pb.le pj bin.2.2.2.1) pt.le)
          (Real.rpow_nonneg (dominates U bin.1).1.le _)
      _ ≤ (B/J)^t * (c*B^θ*D^m*J^(4-4*α)) := by rw [← Finset.mul_sum]; gcongr
      _ = (c*B^θ)*((B/J)^t*(D^m*J^(4-4*α))) := by ring
      _ ≤ (c*B^θ)*(M^p*B^t*R^((m:ℝ)+p)) := mul_le_mul_of_nonneg_left scale (by positivity)
      _ = W := by dsimp only [W,v]; rw [Real.rpow_add pb]; ring
  have levels : (b:ℝ)+1 ≤ k*B^θ := calc
    _ ≤ l*H^θ := dyadicLevels_bound hH hθ low
    _ ≤ l*((M*A)*B)^θ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hH)
      ((mul_le_mul_of_nonneg_left cutoff (zero_le_one.trans hM)).trans_eq (mul_assoc ..).symm) hθ.le)
      (by dsimp only [l]; positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ M*A) pb.le]; dsimp only [k]; ring

  intro g ge
  have compare : ∑ U ∈ S, (B/relMinimum U 1)^t*(g U)^(-α) ≤ ∑ U ∈ S, f U := by
    refine Finset.sum_le_sum fun U hu ↦ mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (dominates U (members U hu).1).1 (ge U hu) (by linarith))
      (Real.rpow_nonneg (div_nonneg pb.le (zero_le_one.trans (heights U hu).1)) _)
  refine compare.trans ?_
  calc
    _ = ∑ j ∈ bins, ∑ U ∈ layer j, f U := (Finset.sum_fiberwise_of_maps_to index f).symm
    _ ≤ ∑ _j ∈ bins, W := Finset.sum_le_sum per
    _ = ((b:ℝ)+1)^2*W := by simp [bins,range,pow_two]
    _ ≤ (k*B^θ)^2*W := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) levels 2) wpos
    _ = (k^2*v)*B^(t+ε)*R^((m:ℝ)+p) := by
      rw [mul_pow, ← Real.rpow_mul_natCast pb.le]
      have loss : B^(θ*(2:ℕ))*B^(t+θ) = B^(t+ε) := by
        rw [← Real.rpow_add pb]; congr 1; dsimp only [θ]; push_cast; ring
      dsimp only [W]
      rw [← loss]
      ring

end DimensionGrowth
