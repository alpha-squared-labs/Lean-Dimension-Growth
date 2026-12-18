/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FrameCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import Mathlib.Tactic

/-! A negative moment of the first minimum for arbitrary ranks. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

theorem weightedBin {r n : ℕ} (p : ℝ) (hp : 0 ≤ p) (top : p ≤ (r:ℝ))
    {J P D : ℝ} (one : 1 ≤ J) (width : J^r ≤ P) (bound : P ≤ D) :
    P^n*J^r*(J^p)⁻¹ ≤ D^((n:ℝ)+1-p/r) := by
  have jp := zero_lt_one.trans_le one
  have pp := (pow_pos jp r).trans_le width
  have dp := pp.trans_le bound
  by_cases rz : r = 0
  · subst r
    have zp : p = 0 := by simpa using le_antisymm (show p ≤ 0 by simpa using top) hp
    rw [zp]
    simp only [pow_zero,Real.rpow_zero,inv_one,mul_one,zero_div,sub_zero]
    rw [Real.rpow_add dp,Real.rpow_one,Real.rpow_natCast]
    exact (pow_le_pow_left₀ pp.le bound n).trans
      (le_mul_of_one_le_right (by positivity) (by simpa using width.trans bound))
  have rp : 0 < (r:ℝ) := by positivity
  have p' : 0 ≤ 1-p/r := sub_nonneg.mpr ((div_le_one rp).mpr top)
  have scale : J^r*(J^p)⁻¹ = (J^r)^(1-p/r) := by
    rw [←Real.rpow_natCast_mul jp.le,show (r:ℝ)*(1-p/r) = (r:ℝ)-p by field_simp,
      Real.rpow_sub jp,Real.rpow_natCast,div_eq_mul_inv]
  rw [mul_assoc,scale,add_sub_assoc,Real.rpow_add dp,Real.rpow_natCast]
  exact mul_le_mul (pow_le_pow_left₀ pp.le bound n)
    (Real.rpow_le_rpow (by positivity) (width.trans bound) p') (by positivity) (by positivity)

def Claim.sharpMinimumMoment : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n r : ℕ), 0 < r →
    ∀ p η : ℝ, 0 ≤ p → p ≤ (r:ℝ) → 0 < η → ∃ C > (0:ℝ), ∀ D ≥ (1:ℝ),
    ∀ T : Finset (Submodule K (Vec K n)), (∀ U ∈ T, finrank K U = r ∧ planeHeight U ≤ D) →
    ∑ U ∈ T, ((relMinimum U 1)^p)⁻¹ ≤ C*D^((n:ℝ)-p/r+η)

theorem Result.sharpMinimumMoment : Claim.sharpMinimumMoment := by
  intro K _ _ n r hr p η hp top hη
  cases n with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro D hd T hT
    have empty : T = ∅ := Finset.eq_empty_of_forall_notMem fun U hu ↦ by
      have le := Submodule.finrank_le U
      rw [finrank_fin_fun,(hT U hu).1] at le
      omega
    rw [empty,Finset.sum_empty]
    exact mul_nonneg one_pos.le (Real.rpow_nonneg (zero_le_one.trans hd) _)
  | succ n =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    let N := (r+1)*(n+1)
    let chart : Chart (Alg K) N := ⟨[], []⟩
    have cx : complexity (Set.univ : Set (Vec (Alg K) N)) (N+1) :=
      ⟨by omega,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
    have dim : dimAtMost (Set.univ : Set (Vec (Alg K) N)) (((r+1)*(n+1)-0:ℕ):ℤ) :=
      Or.inr ⟨N,affineDim_univ N,by simp [N]⟩
    obtain ⟨G,hg,frames⟩ := grassmannFrame_count K (N+1) r n
    obtain ⟨A,ha,cover⟩ := shortSubspace_minimumWidthCover K (n+1) (r+1) hr η hη
    have gp := zero_lt_one.trans_le hg
    have ap := zero_lt_one.trans_le ha
    let t := (n:ℝ)+1-p/((r+1:ℕ):ℝ)
    refine ⟨A*(G*4^p)*A^t,by positivity,?_⟩
    intro D hd T hT
    have dp := zero_lt_one.trans_le hd
    obtain ⟨m,L,size,ok,hit⟩ := cover D hd
    let good (j : Fin m) (U : Submodule K (Vec K (n+1))) :=
      ∀ i, L j i ≤ 4*relMinimum U (i.val+1) ∧ 2*relMinimum U (i.val+1) ≤ L j i
    let S (j) := T.filter (good j)
    let w (U : Submodule K (Vec K (n+1))) := ((relMinimum U 1)^p)⁻¹
    have unit (U) (hu : U ∈ T) : 1 ≤ relMinimum U 1 := relMinimum_one_le U le_rfl (by rw [(hT U hu).1]; omega)
    have wp (U) (hu : U ∈ T) : 0 ≤ w U :=
      inv_nonneg.mpr (Real.rpow_nonneg (zero_le_one.trans (unit U hu)) _)
    have bin (j : Fin m) : ∑ U ∈ S j, w U ≤ G*4^p*(A*D)^t := by
      obtain ⟨lo,ord,prod⟩ := ok j
      let J := L j 0
      let P := ∏ i, L j i
      have jp : 0 < J := zero_lt_one.trans_le (lo 0)
      have lower : J^(r+1) ≤ P := by
        rw [←Fin.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ jp.le) (fun i _ ↦ ord i)
      have inside : ∀ U ∈ (S j : Set _), ∃ z : Fin (r+1) → Vec K (n+1), LinearIndependent K z ∧
          Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K (n+1) (L j i) := by
        intro U hu
        obtain ⟨inT,fit⟩ := Finset.mem_filter.mp hu
        exact frame_of_minimumWidths U (hT _ inT).1 (L j) (fun i ↦ (fit i).2)
      have count : ((S j).card:ℝ) ≤ G*P^n*J^(r+1) := by
        simpa only [Set.ncard_coe_finset,pow_zero,div_one] using
          (frames (S j) Set.univ 0 (L j) (Nat.zero_le _) (lo 0) ord cx dim inside
            (fun _ _ _ ↦ Set.mem_univ _)).2
      have val U (hu : U ∈ S j) : w U ≤ 4^p*(J^p)⁻¹ := by
        obtain ⟨mem,fit⟩ := Finset.mem_filter.mp hu
        have up := zero_lt_one.trans_le (unit U mem)
        have le : J ≤ 4*relMinimum U 1 := (fit 0).1
        have base := Real.rpow_le_rpow jp.le le hp
        rw [Real.mul_rpow (by norm_num) up.le] at base
        dsimp only [w]
        rw [←div_eq_mul_inv,inv_eq_one_div]
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using base)
      calc
        _ ≤ ∑ _U ∈ S j, 4^p*(J^p)⁻¹ := Finset.sum_le_sum val
        _ = ((S j).card:ℝ)*(4^p*(J^p)⁻¹) := by simp
        _ ≤ G*P^n*J^(r+1)*(4^p*(J^p)⁻¹) := mul_le_mul_of_nonneg_right count (by positivity)
        _ = G*4^p*(P^n*J^(r+1)*(J^p)⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (weightedBin p hp top (lo 0) lower prod) (by positivity)
    calc
      _ ≤ ∑ U ∈ T, ∑ j : Fin m, if good j U then w U else 0 := by
        refine Finset.sum_le_sum fun U hu ↦ ?_
        obtain ⟨j,hj⟩ := hit U (hT U hu).1 (hT U hu).2
        have ne := Finset.single_le_sum (f:=fun k ↦ if good k U then w U else (0:ℝ))
          (fun _ _ ↦ by split <;> [exact wp U hu; exact le_rfl]) (Finset.mem_univ j)
        rw [ite_eq_left (show good j U from hj)] at ne
        exact ne
      _ = ∑ j, ∑ U ∈ S j, w U := by rw [Finset.sum_comm]; simp only [S,Finset.sum_filter]
      _ ≤ ∑ _j : Fin m, G*4^p*(A*D)^t := Finset.sum_le_sum fun j _ ↦ bin j
      _ = (m:ℝ)*(G*4^p*(A*D)^t) := by simp
      _ ≤ A*D^η*(G*4^p*(A*D)^t) := mul_le_mul_of_nonneg_right size (by positivity)
      _ = _ := by
        rw [Real.mul_rpow ap.le dp.le,Nat.cast_succ,Real.rpow_add dp]
        dsimp [t]
        ring

end DimensionGrowth
