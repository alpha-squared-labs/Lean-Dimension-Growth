/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSectionHeights
import Mathlib.Data.Set.Card.Arithmetic

/-! Summing the contributions of rational planes of relative Plücker
height at most B in a fixed chart. -/

public noncomputable section
open Module
namespace DimensionGrowth

theorem cardBound_of_finite_cover {α ι : Type*} [Fintype ι] (S : Set α) (T : ι → Set α)
    (cover : ∀ x ∈ S, ∃ i, x ∈ T i) {D : ℝ} (bounds : ∀ i, CardBound (T i) D) :
    CardBound S (Fintype.card ι * D) := by
  classical
  have sub : S ⊆ ⋃ i, T i := fun x hx ↦ Set.mem_iUnion.mpr (cover x hx)
  have fin := Set.finite_iUnion fun i ↦ (bounds i).1
  refine ⟨fin.subset sub, ?_⟩
  calc
    _ ≤ ∑ i, ((T i).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub fin).trans (Set.ncard_iUnion_le_of_fintype T)
    _ ≤ ∑ _ : ι, D := Finset.sum_le_sum fun i _ ↦ (bounds i).2
    _ = _ := by simp

/-- A union bound retaining the arithmetic estimate for the number of
members, also when the index set is empty. -/
theorem cardBound_of_set_cover {α ι : Type*} {I : Set ι} {a b : ℝ}
    (indices : CardBound I a) (S : Set α) (T : I → Set α)
    (cover : ∀ x ∈ S, ∃ i, x ∈ T i) (hb : 0 ≤ b) (each : ∀ i, CardBound (T i) b) :
    CardBound S (a*b) := by
  classical
  let _ := indices.1.fintype
  refine (cardBound_of_finite_cover S T cover each).weaken ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact mul_le_mul_of_nonneg_right indices.2 hb

private theorem plane_dyadic_cost {B R A c η : ℝ} (hR : 1 ≤ R) (rb : R ≤ B)
    (ha : 0 ≤ A) (hc : 0 ≤ c) (hη : 0 ≤ η) :
    (A*(2*R)^(2+η))*(c*(B^2+B^3/R)) ≤ (2*(A*2^(2+η)*c))*B^(4+η) := by
  have pr := zero_lt_one.trans_le hR
  have pb := pr.trans_le rb
  have cancel : R^2*(B^2+B^3/R) = R^2*B^2+R*B^3 := by field_simp
  have small : R^2*(B^2+B^3/R) ≤ 2*B^4 := by
    rw [cancel]
    calc
      _ ≤ B^2*B^2+B*B^3 := add_le_add
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pr.le rb _) (sq_nonneg B))
        (mul_le_mul_of_nonneg_right rb (pow_nonneg pb.le _))
      _ = _ := by ring
  calc
    _ = (A*2^(2+η)*c)*(R^η*(R^2*(B^2+B^3/R))) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) pr.le, Real.rpow_add pr, Real.rpow_two]; ring
    _ ≤ (A*2^(2+η)*c)*(B^η*(2*B^4)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.rpow_le_rpow pr.le rb hη) small (by positivity) (Real.rpow_nonneg pb.le _)) (by positivity)
    _ = _ := by rw [Real.rpow_add pb]; norm_num; ring

/-- From O(R^(2+η)) rational parameters per height cutoff, the original
points on all member planes of height at most B cost O(B^(4+2η)).
Both constants are uniform in the pivot and the parameter family. -/
theorem shortPlaneChart_height_sum (K : Type) [Field K] [NumberField K] (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (T : Set (Vec K 9)),
      (∀ R : ℝ, 2 ≤ R → CardBound {W ∈ T | planeHeight (LinearMap.range (chartSectionMap e W)) ≤ R}
        (A*R^(2+η))) → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {x : Point K 6 | ∃ W ∈ T, planeHeight (LinearMap.range (chartSectionMap e W)) ≤ B ∧
        x ∈ linearPoints (LinearMap.range (chartSectionMap e W))} B) (C*B^(4+2*η)) := by
  classical
  obtain ⟨c, hc, planes⟩ := linearSpacePoint_height_count K 6 2
  let D := 2*(A*2^(2+η)*c)
  let L := 1/(η*Real.log 2)+1
  have pc := zero_lt_one.trans_le hc
  have pd : 0 < D := by dsimp [D]; positivity
  have pl : 0 < L := by dsimp [L]; positivity
  refine ⟨L*D, mul_pos pl pd, ?_⟩
  intro e T params B hB
  let V (W : Vec K 9) := LinearMap.range (chartSectionMap e W)
  let J (W : Vec K 9) := planeHeight (V W)
  obtain ⟨m, low, high⟩ := exists_nat_pow_near hB (by norm_num : (1:ℝ) < 2)
  let R (i : Fin (m+1)) := (2:ℝ)^i.val
  let bin (i : Fin (m+1)) := {W ∈ T | R i ≤ J W ∧ J W ≤ 2*R i}
  let pts (i : Fin (m+1)) := atHeight {x : Point K 6 | ∃ W ∈ bin i, x ∈ linearPoints (V W)} B
  have each (i : Fin (m+1)) : CardBound (pts i) (D*B^(4+η)) := by
    have unit : 1 ≤ R i := one_le_pow₀ (by norm_num)
    have pr := zero_lt_one.trans_le unit
    have rb : R i ≤ B := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt_succ i.isLt)).trans low
    have cap := params (2*R i) (by linarith)
    have incl : bin i ⊆ {W ∈ T | J W ≤ 2*R i} := fun _ h ↦ ⟨h.1, h.2.2⟩
    let fin := cap.1.subset incl
    let _ := fin.fintype
    have rank (W : Vec K 9) : finrank K (V W) = 3 :=
      (LinearMap.finrank_range_of_inj (chartSectionMap_injective e W)).trans (finrank_fin_fun K)
    have bound := cardBound_of_finite_cover (pts i)
      (fun W : bin i ↦ atHeight (linearPoints (V W.val)) B)
      (by rintro x ⟨⟨W, hW, hx⟩, height⟩; exact ⟨⟨W, hW⟩, hx, height⟩)
      (D := c*(B^2+B^3/R i)) (fun W ↦ (planes _ (rank W.val) B hB).weaken
        (mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_left
          (by positivity) pr W.property.2.1) _) pc.le))
    have num : (Fintype.card (bin i) : ℝ) ≤ A*(2*R i)^(2+η) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Nat.cast_le.mpr (Set.ncard_le_ncard incl cap.1)).trans cap.2
    exact bound.weaken ((mul_le_mul_of_nonneg_right num (by positivity)).trans (plane_dyadic_cost unit rb hA.le pc.le hη.le))
  refine (cardBound_of_finite_cover _ pts ?_ each).weaken ?_
  · rintro x ⟨⟨W, hW, small, hxW⟩, height⟩
    have unit : 1 ≤ J W := Height.one_le_mulHeight _
    obtain ⟨j, lj, hj⟩ := exists_nat_pow_near unit (by norm_num : (1:ℝ) < 2)
    have jm : j < m+1 := by
      by_contra! ge
      exact high.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ge).trans (lj.trans small))
    exact ⟨⟨j, jm⟩, ⟨W, ⟨hW, lj, by simpa only [R, pow_succ'] using hj.le⟩, hxW⟩, height⟩
  · rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (L*B^η)*(D*B^(4+η)) := mul_le_mul_of_nonneg_right (dyadicLevels_bound hB hη low) (by positivity)
      _ = (L*D)*B^(4+2*η) := by
        rw [show 4+2*η = η+(4+η) by ring, Real.rpow_add (zero_lt_one.trans_le hB) η (4+η)]
        ring

end DimensionGrowth
