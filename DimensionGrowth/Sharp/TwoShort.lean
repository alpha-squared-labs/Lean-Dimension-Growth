/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSectionHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount
public import DimensionGrowth.Sharp.MarkedFour
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import Mathlib.Tactic

/-! Exact endpoint. Adapted from GrassmannHeightCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven


theorem containing (K : Type) [Field K] [NumberField K] (r l : ℕ) (hr : 0 < r) (dim : l+r=9)
    (η : ℝ) (pos : 0 < η) :
    ∃ C > (0:ℝ), ∀ (V : Submodule K (Vec K 9)), finrank K V = 2 → ∀ D ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K 9) | finrank K U = l ∧ planeHeight U ≤ D ∧ V ≤ U}
        (C*D^(7+η)) := by
  obtain ⟨A, hA, cover⟩ := shortSubspace_minimumWidthCover K 9 r hr η pos
  obtain ⟨c,hc,side⟩ := subspaceBox_height_count K 9
  refine ⟨A*((2*c)^r*A^7),by positivity,?_⟩
  intro V rank D hD
  let W := coordinateAnnihilator V
  have wr : finrank K W = 6+1 := by
    have sum := coordinateAnnihilator_rank V
    unfold W; omega
  obtain ⟨m,L,count,widths,bins⟩ := cover D hD
  let col (j : Fin m) (i : Fin r) := translateSet W 0 ∩ integralBox K 9 (L j i)
  let frames (j : Fin m) := {z : Fin r → Vec K 9 | ∀ i, z i ∈ col j i}
  let space (z : Fin r → Vec K 9) := coordinateAnnihilator (Submodule.span K (Set.range z))
  let parts (j : Fin m) := space '' frames j
  have each (j : Fin m) : CardBound (parts j) ((2*c)^r*(A*D)^7) := by
    have bound (i) : CardBound (col j i) (2*c*L j i^7) := by
      have unit := (widths j).1 i
      apply (side W 6 wr 0 _ unit).weaken
      have x := pow_le_pow_right₀ unit (by decide : 6 ≤ 7)
      have y := div_le_self (by positivity : 0 ≤ L j i^7) (show 1 ≤ planeHeight W from Height.one_le_mulHeight _)
      norm_num
      exact (mul_le_mul_of_nonneg_left (add_le_add x y) (zero_le_one.trans hc)).trans_eq (by ring)
    have b : CardBound (frames j) (∏ i, 2*c*L j i^7) := CardBound.pi bound
    refine ⟨b.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le b.1)).trans (b.2.trans ?_)⟩
    rw [Finset.prod_mul_distrib,Fin.prod_const,Finset.prod_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans ((widths j).1 i)) (widths j).2.2 _) (by positivity)
  refine (cardBound_of_finite_cover _ parts ?_ each).weaken ?_
  · rintro U ⟨rk,short,sub⟩
    let N := coordinateAnnihilator U
    have nr : finrank K N = r := by
      have sum := coordinateAnnihilator_rank U
      unfold N; omega
    obtain ⟨j,fit⟩ := bins N nr (by rw [show N = coordinateAnnihilator U from rfl,coordinateAnnihilator_height]; exact short)
    obtain ⟨z,_,span,size⟩ := frame_of_minimumWidths N nr _ (fun i ↦ (fit i).2)
    refine ⟨j,z,fun i ↦ ⟨?_,size i⟩,by unfold space; rw [span,coordinateAnnihilator_involutive]⟩
    have h : z i ∈ N := span ▸ Submodule.subset_span (Set.mem_range_self i)
    have hw : z i ∈ W := (mem_coordinateAnnihilator _ _).mpr fun w hw ↦
      (mem_coordinateAnnihilator _ _).mp h w (sub hw)
    change z i - 0 ∈ W
    rwa [sub_zero]
  · rw [Fintype.card_fin]
    calc
      _ ≤ (A*D^η)*((2*c)^r*(A*D)^7) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hD),Real.rpow_ofNat]; ring

theorem twoShort (K : Type) [Field K] [NumberField K] (r l : ℕ) (hr : 0 < r)
    (hl : 2 ≤ l) (dim : l+r=9) (η : ℝ) (pos : 0 < η) :
    ∃ C > (0:ℝ), ∀ D ≥ (1:ℝ), ∀ T ≥ (1:ℝ),
      CardBound {U : Submodule K (Vec K 9) |
        finrank K U = l ∧ planeHeight U ≤ D ∧ relMinimum U 2 ≤ T} (C*T^18*D^(7+η)) := by
  obtain ⟨c,hc,contain⟩ := containing K r l hr dim η pos
  obtain ⟨a,ha,count⟩ := ambientFrameWidths_count K 9 2
  refine ⟨a*2^18*c,by positivity,?_⟩
  intro D hd T ht
  let S := {V : Submodule K (Vec K 9) | finrank K V = 2 ∧ ∃ z : Fin 2 → Vec K 9,
        Submodule.span K (Set.range z) = V ∧ ∀ i, z i ∈ integralBox K 9 (2*T)}
  have base : CardBound S (a*(2*T)^18) := by
    have h := count (fun _ ↦ 2*T) (fun _ ↦ by linarith)
    rw [Fin.prod_const,← pow_mul] at h
    exact h.subset fun _ v ↦ v.2
  let part (V : S) := {U : Submodule K (Vec K 9) | finrank K U = l ∧ planeHeight U ≤ D ∧ V.val ≤ U}
  refine (cardBound_of_set_cover base _ part ?_ (by positivity : 0 ≤ c*D^(7+η))
    (fun V ↦ contain V.val V.property.1 D hd)).weaken (by exact le_of_eq (by ring))
  rintro U ⟨rk,low,small⟩
  obtain ⟨z,ind,span,box⟩ := frame_of_minimumWidths U rk (fun i ↦ 2*relMinimum U (i.val+1)) (fun _ ↦ le_rfl)
  let e := Fin.castLE hl
  let V := Submodule.span K (Set.range (z ∘ e))
  have vs : V ∈ S := by
    refine ⟨by unfold V; rw [finrank_span_eq_card (ind.comp e (Fin.castLE_injective hl)),Fintype.card_fin],
      z ∘ e,rfl,fun i ↦ ⟨(box (e i)).1,fun j v ↦ ((box (e i)).2 j v).trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_left ((relMinimum_mono U (show (e i).val+1 ≤ 2 from i.isLt)
      (by omega)).trans small) (by norm_num)
  refine ⟨⟨V,vs⟩,rk,low,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨i,rfl⟩
  exact span ▸ Submodule.subset_span (Set.mem_range_self (e i))

end DimensionGrowth.SharpSeven
