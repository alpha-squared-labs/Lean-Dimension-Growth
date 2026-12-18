/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ProjectiveConeBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.ShortCubicSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
import Mathlib.Data.Set.Card.Arithmetic

import Mathlib.Tactic

/-! A truncated form of SharpProjectiveConeBoxes. The constant is linear
in the input bound. Only heights at most twice the box width are used. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem truncatedConeBox (K : Type) [Field K] [NumberField K] (n m : ℕ) (hm : 2 ≤ m) :
    ∃ C > (0:ℝ), ∀ A ≥ (1:ℝ), ∀ S : Set (Point K n), ∀ X : Set (Vec K n),
      (∀ x ∈ X, ∀ h : x ≠ 0, Projectivization.mk K x h ∈ S) →
      ∀ B ≥ (1:ℝ), (∀ R, 2 ≤ R → R ≤ 2*B → CardBound (atHeight S R) (A*R^m)) →
        CardBound (X ∩ integralBox K n B) (C*A*B^m) := by
  classical
  let u := (m:ℝ)
  have hu : 2 ≤ u := by dsimp [u]; exact_mod_cast hm
  obtain ⟨c,one,lines⟩ := subspaceBox_height_count K n
  let L := (2:ℝ)^u*(2*c)
  have lp : 0 < L := by dsimp [L]; positivity
  refine ⟨1+2*L,by positivity,?_⟩
  intro A ha S X lift B big proj
  let D := A*(2:ℝ)^u*(2*c)
  have dp : 0<D := by dsimp [D]; positivity
  have bp := zero_lt_one.trans_le big
  obtain ⟨jMax,lo,hi⟩ := exists_nat_pow_near big (by norm_num : (1:ℝ)<2)
  let H (i : Fin (jMax+1)) := (2:ℝ)^i.val
  let bin (i : Fin (jMax+1)) := {p∈S | H i≤p.mulHeight ∧ p.mulHeight≤2*H i}
  let line (p : Point K n) := translateSet (K ∙ p.rep) 0 ∩ integralBox K n B
  let pts (i : Fin (jMax+1)) := ⋃ p : bin i,line p.val
  have each (i : Fin (jMax+1)) : CardBound (pts i) (H i*(D*B^(u-1))) := by
    let t := H i
    have unit : 1≤t := one_le_pow₀ (by norm_num)
    have tp := zero_lt_one.trans_le unit
    have tb : t≤B := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_of_lt_succ i.isLt)).trans lo
    have capP : CardBound (atHeight S (2*t)) (A*(2*t)^u) := by
      simpa only [u,Real.rpow_natCast] using proj (2*t) (by linarith) (by linarith)
    have cap := capP.subset (S:=bin i) (fun _ h ↦ ⟨h.1,h.2.2⟩)
    have per (p : bin i) : CardBound (line p.val) (2*c*(B/t)) := by
      have count := lines (K ∙ p.val.rep) 0 (finrank_span_singleton p.val.rep_ne_zero) 0 B big
      rw [planeHeight_pointSpan,Nat.zero_add,pow_zero,pow_one] at count
      have q := div_le_div_of_nonneg_left bp.le tp p.property.2.1
      exact count.weaken ((mul_le_mul_of_nonneg_left (add_le_add ((one_le_div tp).mpr tb) q) (zero_le_one.trans one)).trans_eq (by ring))
    apply (cardBound_of_set_cover cap (pts i) (fun p ↦ line p.val)
      (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0≤2*c*(B/t)) per).weaken
    have power := Real.rpow_le_rpow tp.le tb (show 0≤u-2 by linarith)
    calc
      A*(2*t)^u*(2*c*(B/t))=t*(D*(t^(u-2)*B)) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) tp.le,Real.rpow_sub tp,Real.rpow_two]
        dsimp only [D]; field_simp
      _ ≤ t*(D*(B^(u-2)*B)) := by gcongr
      _ = _ := by rw [←Real.rpow_add_one bp.ne',show u-2+1=u-1 by ring]
  have whole : CardBound (⋃ i,pts i) (2*D*B^u) := by
    refine ⟨Set.finite_iUnion fun i ↦ (each i).1,?_⟩
    have mass : (∑ i,H i)≤2*B := (dyadicWidths_sum_le jMax).trans (by gcongr)
    calc
      _ ≤ ∑ i,((pts i).ncard:ℝ) := by exact_mod_cast Set.ncard_iUnion_le_of_fintype pts
      _ ≤ ∑ i,H i*(D*B^(u-1)) := Finset.sum_le_sum fun i _ ↦ (each i).2
      _ = (∑ i,H i)*(D*B^(u-1)) := (Finset.sum_mul ..).symm
      _ ≤ (2*B)*(D*B^(u-1)) := mul_le_mul_of_nonneg_right mass (by positivity)
      _ = _ := by rw [Real.rpow_sub_one bp.ne']; field_simp
  have origin : CardBound ({0} : Set (Vec K n)) 1 := ⟨Set.finite_singleton _,by simp⟩
  refine ((origin.union whole).subset ?_).weaken ?_
  · rintro x ⟨mem,box⟩
    by_cases hx : x=0
    · exact Or.inl hx
    let p := Projectivization.mk K x hx
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K x hx
    change (a:K) • x=p.rep at rep
    have on : p ∈ S := lift x mem hx
    have small : p.mulHeight≤B := by
      rw [Projectivization.mulHeight_mk]
      exact height_of_integralWidth x big (fun i ↦ ⟨box.1 i,box.2 i⟩)
    obtain ⟨j,lj,hj⟩ := exists_nat_pow_near (Projectivization.one_le_mulHeight p) (by norm_num : (1:ℝ)<2)
    have jm : j<jMax+1 := by
      by_contra! ge
      exact hi.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ge).trans (lj.trans small))
    have inside : p∈bin ⟨j,jm⟩ := ⟨on,lj,by simpa only [H,pow_succ'] using hj.le⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨j,jm⟩,Set.mem_iUnion.mpr ⟨⟨p,inside⟩,?_,box⟩⟩)
    change x-0∈K ∙ p.rep
    rw [sub_zero]
    exact Submodule.mem_span_singleton.mpr ⟨(a:K)⁻¹,by rw [←rep,inv_smul_smul₀ a.ne_zero]⟩
  · dsimp only [u,L,D]
    simp only [Real.rpow_natCast]
    linarith only [one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ big (n:=m))]

end DimensionGrowth
