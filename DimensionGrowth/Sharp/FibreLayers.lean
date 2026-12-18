/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NearTags
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseReduction
import Mathlib.Tactic

/-! A single layer contains one small cluster per value of the
projection. Its number of clusters does not enter the sum. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SharpHeavy
open SharpNear

variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

def narrow (Z : Vec K n →ₗ[K] Vec K m) (S : Set (Vec K n)) (R : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, Z x = Z y → x-y ∈ integralBox K n (2^finrank ℚ K*R)

theorem layers (Z : Vec K n →ₗ[K] Vec K m) {S : Set (Vec K n)} {B R cost : ℝ} {j : ℕ}
    (hR : 0 < R) (le : R ≤ B) (box : S ⊆ integralBox K n B) (thinS : thin Z.ker j S)
    (hc : 0 ≤ cost)
    (each : ∀ X ⊆ S, narrow Z X R → CardBound X cost) :
    CardBound S (packConst K n*(B/R)^j*cost) := by
  classical
  have bp := hR.trans_le le
  have pc := packPos K n
  have fin : S.Finite := (translatedBox_minima (⊤ : Submodule K (Vec K n)) 0
    (max 1 B) (le_max_left ..)).1.subset fun _ h ↦
    ⟨show _ ∈ (⊤ : Submodule K (Vec K n)) from Submodule.mem_top,
      (box h).1,fun i v ↦ ((box h).2 i v).trans (le_max_right ..)⟩
  obtain ⟨T,sub,sep,hit⟩ := centres Z.ker S R fin
  let fibres (q : Vec K m) := {x ∈ T | Z x = q}
  let N := ⌊packConst K n*(B/R)^j⌋₊
  have available (q : Vec K m) : Nonempty (fibres q ↪ Fin N) := by
    have fs : fibres q ⊆ S := fun _ hx ↦ sub hx.1
    have one : CardBound (Z.ker.mkQ '' fibres q) 1 := by
      rcases (fibres q).eq_empty_or_nonempty with h|⟨a,ha⟩
      · rw [h,Set.image_empty]
        exact ⟨Set.finite_empty,by simp⟩
      have cover : Z.ker.mkQ '' fibres q ⊆ {Z.ker.mkQ a} := by
        rintro _ ⟨x,hx,rfl⟩
        exact (Submodule.Quotient.eq Z.ker).mpr
          (LinearMap.mem_ker.mpr (by rw [map_sub,hx.2,ha.2,sub_self]))
      exact CardBound.subset (T:={Z.ker.mkQ a}) ⟨Set.finite_singleton _,by simp⟩ cover
    have card := countByImage hR le box thinS le_rfl fs
      (fun x hx y hy ↦ sep x hx.1 y hy.1) one
    let := card.1.fintype
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact Nat.le_floor (by simpa only [one_mul] using card.2)
  let key (q) := (available q).some
  let X (i : Fin N) := {x ∈ S | ∃ y : fibres (Z x), key (Z x) y = i ∧ x-y.val ∈ integralBox K n R}
  have cov (x) (hx : x ∈ S) : ∃ i, x ∈ X i := by
    by_cases mem : x ∈ T
    · let a : fibres (Z x) := ⟨x,mem,rfl⟩
      exact ⟨key (Z x) a,hx,a,rfl,by
        change x-x ∈ _
        rw [sub_self]
        exact ⟨fun _ ↦ isIntegral_zero,fun _ v ↦ by simpa [zero_pow finrank_pos.ne'] using hR.le⟩⟩
    obtain ⟨y,hy,dir,w⟩ := hit x hx mem
    have eq : Z y = Z x := by simpa [LinearMap.mem_ker,sub_eq_zero] using
      (Z.ker.neg_mem dir : -(x-y) ∈ Z.ker)
    let a : fibres (Z x) := ⟨y,hy,eq⟩
    exact ⟨key (Z x) a,hx,a,rfl,w⟩
  have width (i : Fin N) : narrow Z (X i) R := by
    rintro x ⟨_,u,hu,wu⟩ y ⟨_,v,hv,wv⟩ eq
    have unique {q t} (e : q = t) (a : fibres q) (b : fibres t) (he : key q a = key t b) : a.val = b.val := by
      subst t
      exact congrArg Subtype.val ((key _).injective he)
    have same := unique eq u v (hu.trans hv.symm)
    rw [same] at wu
    simpa only [sub_sub_sub_cancel_right] using integralDifference_mem hR.le wu wv
  refine (cardBound_of_finite_cover S X cov (fun i ↦ each (X i) (fun _ h ↦ h.1) (width i))).weaken ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hc

end DimensionGrowth.SharpHeavy
