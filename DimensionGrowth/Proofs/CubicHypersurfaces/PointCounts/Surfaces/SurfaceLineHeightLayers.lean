/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeSurfaceLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineReciprocals
import Mathlib.Tactic

/-! The critical reciprocal-height sum for lines on surfaces of
degree four or higher, including the lines with arbitrarily large
Plücker height selected by an auxiliary equation. -/

public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

theorem linearHeight_reciprocal_sum {α : Type*} {H B M : ℝ} (bOne : 1≤B)
    (h : α → ℝ) (unit : ∀ x,1≤h x) (S : Set α)
    (count : ∀ R≥(2:ℝ),CardBound {x∈S | h x≤R} (H*R))
    (T : Finset α) (incl : ↑T⊆S) (size : (T.card:ℝ)≤M*B) :
    ∑ x∈T,(h x)⁻¹≤2*H*(1+Real.log B/Real.log 2)+M := by
  have hp : 0≤H := by
    have num := (count 2 le_rfl).2
    exact (mul_nonneg_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp
      ((Nat.cast_nonneg _).trans num)
  have bp := zero_lt_one.trans_le bOne
  obtain ⟨m,lowB,highB⟩ := exists_nat_pow_near bOne (by norm_num : (1:ℝ)<2)
  choose level lo hi using fun x : α ↦ exists_nat_pow_near (unit x) (by norm_num : (1:ℝ)<2)
  let short := T.filter fun x ↦ level x≤m
  let long := T.filter fun x ↦ ¬level x≤m
  let bin (i : ℕ) := short.filter fun x ↦ level x=i
  have index (x) (hx : x∈short) : level x∈Finset.range (m+1) :=
    Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega)
  have per (i : ℕ) : ∑ x∈bin i,(h x)⁻¹≤2*H := by
    let L := (2:ℝ)^i
    have lp : 0<L := by dsimp [L]; positivity
    have lOne : 1≤L := one_le_pow₀ (by norm_num)
    have part := count (2*L) (by linarith)
    have sub : ↑(bin i)⊆{x∈S | h x≤2*L} := by
      intro x hx
      obtain ⟨mem,e⟩ := Finset.mem_filter.mp hx
      exact ⟨incl (Finset.mem_filter.mp mem).1,by simpa only [L,e,pow_succ'] using (hi x).le⟩
    have cap : ((bin i).card:ℝ)≤H*(2*L) := (Nat.cast_le.mpr
      (by simpa using Set.ncard_le_ncard sub part.1 : (bin i).card≤_)).trans part.2
    calc
      _ ≤ ∑ _x∈bin i,L⁻¹ := Finset.sum_le_sum fun x hx ↦
        inv_anti₀ lp (by simpa only [L,(Finset.mem_filter.mp hx).2] using lo x)
      _ = ((bin i).card:ℝ)*L⁻¹ := by simp
      _ ≤ H*(2*L)*L⁻¹ := mul_le_mul_of_nonneg_right cap (inv_nonneg.mpr lp.le)
      _ = 2*H := by field_simp
  have logTwo : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have mLe : (m:ℝ)≤Real.log B/Real.log 2 := (le_div_iff₀ logTwo).mpr (by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) lowB)
  have first : ∑ x∈short,(h x)⁻¹≤2*H*(1+Real.log B/Real.log 2) := calc
    _ = ∑ i∈Finset.range (m+1),∑ x∈bin i,(h x)⁻¹ := (Finset.sum_fiberwise_of_maps_to index _).symm
    _ ≤ ∑ _i∈Finset.range (m+1),2*H := Finset.sum_le_sum (fun i _ ↦ per i)
    _ ≤ _ := by simpa [mul_comm,add_comm] using mul_le_mul_of_nonneg_left (add_le_add_left mLe 1) (show 0≤2*H by positivity)
  have second : ∑ x∈long,(h x)⁻¹≤M := calc
    _ ≤ ∑ _x∈long,B⁻¹ := Finset.sum_le_sum fun x hx ↦ inv_anti₀ bp
      (highB.le.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2)
        (by have := (Finset.mem_filter.mp hx).2; omega : m+1≤level x)).trans (lo x)))
    _ = (long.card:ℝ)*B⁻¹ := by simp
    _ ≤ M*B*B⁻¹ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_filter_le ..)).trans size) (inv_nonneg.mpr bp.le)
    _ = M := by field_simp
  exact (Finset.sum_filter_add_sum_filter_not T (fun x ↦ level x≤m) (fun x ↦ (h x)⁻¹)).symm.le.trans
    (add_le_add first second)

/-- The rational lines selected by a cover of degree O(B) contribute
O_{K,δ,M}(B²(1+log B)), even at the critical degree four. -/
theorem fixedDegreeSurface_selectedLinePoints (K : Type) [Field K] [NumberField K] (δ : ℕ)
    (degree : 4≤δ) (M : ℝ) (mPos : 0<M) :
    ∃ C>(0:ℝ),∀ (F : Poly K 4), geoForm δ F → ∀ B≥(2:ℝ),
      ∀ T : Finset (Submodule K (Vec K 4)), ↑T⊆surfaceLines F → (T.card:ℝ)≤M*B →
      CardBound (atHeight {q | ∃ U∈T,q∈linearPoints U} B) (C*B^2*(1+Real.log B)) := by
  obtain ⟨H,hPos,parameters⟩ := fixedDegreeSurface_lineCount K δ (by omega)
  obtain ⟨c,cPos,points⟩ := lineCount K 4
  let D := 1+(Real.log 2)⁻¹
  have logTwo : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have dOne : 1≤D := le_add_of_nonneg_right (inv_nonneg.mpr logTwo.le)
  refine ⟨c*(2*M+2*H*D),by positivity [zero_le_one.trans dOne],?_⟩
  intro F geo B bTwo T inside small
  have bOne : 1≤B := by linarith
  have lPos := Real.log_nonneg bOne
  have dp : (0:ℝ)<δ := by exact_mod_cast (show 0<δ by omega)
  have slope : (4:ℝ)/δ≤1 := (div_le_iff₀ dp).mpr (by rw [one_mul]; exact_mod_cast degree)
  have count (R : ℝ) (two : 2≤R) := (parameters F geo R two).weaken
    (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le (by linarith) slope).trans_eq (Real.rpow_one R)) hPos.le)
  have sum := linearHeight_reciprocal_sum bOne planeHeight (fun _ ↦ Height.one_le_mulHeight _)
    (surfaceLines F) count T inside small
  apply (finiteSurfaceLines_pointCount F T inside B c _ cPos.le sum (fun U line ↦ points U line.1 B bTwo)).weaken
  have scale : 1+Real.log B/Real.log 2≤D*(1+Real.log B) := by
    dsimp only [D]
    rw [div_eq_mul_inv]
    nlinarith only [lPos,inv_nonneg.mpr logTwo.le]
  have base : M*B≤M*B^2*(1+Real.log B) := by
    exact (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr bOne) (zero_le_one.trans bOne)] : B≤B^2) mPos.le).trans
      (le_mul_of_one_le_right (mul_nonneg mPos.le (sq_nonneg _)) (by linarith))
  have pad := le_mul_of_one_le_right mPos.le (by linarith : 1≤1+Real.log B)
  have main := add_le_add (mul_le_mul_of_nonneg_left scale (show 0≤2*H by positivity)) pad
  have budget := add_le_add (small.trans base) (mul_le_mul_of_nonneg_left main (sq_nonneg B))
  exact (mul_le_mul_of_nonneg_left budget cPos.le).trans_eq (by ring)

end DimensionGrowth
