/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card.Arithmetic

/-! The convergent Plücker height sum in the cubic surface count. A sublinear height
count on the Fano curves keeps the surface estimate free of logarithms and
epsilon losses. The estimates apply to distinct lines in a finite cover. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A fixed exponent between 2/3 and 1 absorbs the logarithms in the
degree-at-least-three projective curve estimate. -/
def ruledSurfaceLineParameterEstimate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ H : ℝ, 0 < H ∧ ∀ (F : Poly K 4), geoForm 3 F →
    ruled (geometric F) →
    ∀ R : ℝ, 2 ≤ R → CardBound {U ∈ surfaceLines F | planeHeight U ≤ R} (H*R^(3/4:ℝ))

/-- A geometric series bounds the reciprocal height sum for every finite
selection, in particular independently of the height of the largest line. -/
theorem sublinearHeight_reciprocal_sum {α : Type*} (H : ℝ) (pos : 0 < H) :
    ∃ A : ℝ, 0 < A ∧ ∀ (h : α → ℝ), (∀ x, 1 ≤ h x) → ∀ S : Set α,
      (∀ R : ℝ, 2 ≤ R → CardBound {x ∈ S | h x ≤ R} (H*R^(3/4:ℝ))) →
      ∀ T : Finset α, ↑T ⊆ S → ∑ x ∈ T, (h x)⁻¹ ≤ A := by
  classical
  let c := (2:ℝ)^(3/4:ℝ)
  let r := c/2
  have hc : 0 < c := by positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have small : r < 1 := by
    apply (div_lt_one (by norm_num : (0:ℝ) < 2)).mpr
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) (by norm_num : (3/4:ℝ) < 1)).trans_eq (Real.rpow_one 2)
  refine ⟨H*c*(1-r)⁻¹, mul_pos (mul_pos pos hc) (inv_pos.mpr (sub_pos.mpr small)), ?_⟩
  intro h unit S count T incl
  choose level lo hi using fun U : α ↦
    exists_nat_pow_near (unit U) (by norm_num : (1:ℝ) < 2)
  let levels := T.image level
  let bin (j : ℕ) := T.filter fun U ↦ level U = j
  have per (j : ℕ) : ∑ U ∈ bin j, (h U)⁻¹ ≤ (H*c)*r^j := by
    let D := (2:ℝ)^j
    have d : 1 ≤ D := one_le_pow₀ (by norm_num)
    have pd := zero_lt_one.trans_le d
    have bound := count (2*D) (by linarith)
    have sub : (bin j : Set _) ⊆ {U ∈ S | h U ≤ 2*D} := by
      intro U hu
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hu
      exact ⟨incl mem, by simpa only [D,eq,pow_succ'] using (hi U).le⟩
    have size : ((bin j).card:ℝ) ≤ H*(2*D)^(3/4:ℝ) := (Nat.cast_le.mpr
      (by simpa using Set.ncard_le_ncard sub bound.1 : (bin j).card ≤ _)).trans bound.2
    have power : D^(3/4:ℝ) = c^j := by
      rw [show D = (2:ℝ)^j from rfl, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ ∑ _U ∈ bin j, D⁻¹ := Finset.sum_le_sum fun U hu ↦
        inv_anti₀ pd (by simpa only [D,(Finset.mem_filter.mp hu).2] using lo U)
      _ = ((bin j).card:ℝ)*D⁻¹ := by simp
      _ ≤ H*(2*D)^(3/4:ℝ)*D⁻¹ := mul_le_mul_of_nonneg_right size (inv_nonneg.mpr pd.le)
      _ = _ := by rw [Real.mul_rpow (by norm_num) pd.le,power]; dsimp only [D,r,c]; rw [div_pow]; ring
  calc
    _ = ∑ j ∈ levels, ∑ U ∈ bin j, (h U)⁻¹ :=
      (Finset.sum_fiberwise_of_maps_to (fun U hU ↦ Finset.mem_image_of_mem level hU) _).symm
    _ ≤ ∑ j ∈ levels, (H*c)*r^j := Finset.sum_le_sum fun j _ ↦ per j
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (((summable_geometric_of_lt_one hr small).sum_le_tsum levels
        (fun j _ ↦ pow_nonneg hr j)).trans_eq (tsum_geometric_of_lt_one hr small)) (mul_nonneg pos.le hc.le)

theorem surfaceLines_reciprocal_sum {K : Type} [Field K] [NumberField K] (H : ℝ) (pos : 0 < H) :
    ∃ A : ℝ, 0 < A ∧ ∀ (F : Poly K 4),
      (∀ R : ℝ, 2 ≤ R → CardBound {U ∈ surfaceLines F | planeHeight U ≤ R} (H*R^(3/4:ℝ))) →
      ∀ T : Finset (Submodule K (Vec K 4)), ↑T ⊆ surfaceLines F → ∑ U ∈ T, (planeHeight U)⁻¹ ≤ A := by
  obtain ⟨A,hA,sum⟩ := sublinearHeight_reciprocal_sum (α := Submodule K (Vec K 4)) H pos
  exact ⟨A,hA,fun F ↦ sum planeHeight (fun _ ↦ Height.one_le_mulHeight _) (surfaceLines F)⟩

/-- Sum the line estimate only over the distinct lines selected by the
auxiliary intersection, including those containing a single point. -/
theorem finiteSurfaceLines_pointCount {K : Type} [Field K] [NumberField K] (F : Poly K 4)
    (T : Finset (Submodule K (Vec K 4))) (incl : ↑T ⊆ surfaceLines F) (B c A : ℝ)
    (hc : 0 ≤ c) (sum : ∑ U ∈ T, (planeHeight U)⁻¹ ≤ A)
    (lines : ∀ U ∈ surfaceLines F, CardBound (atHeight (linearPoints U) B) (c*(1+B^2/planeHeight U))) :
    CardBound (atHeight {q | ∃ U ∈ T, q ∈ linearPoints U} B) (c*((T.card:ℝ)+B^2*A)) := by
  classical
  let S := atHeight {q | ∃ U ∈ T, q ∈ linearPoints U} B
  let points (U : T) := atHeight (linearPoints U.val) B
  have sub : S ⊆ ⋃ U, points U := by
    rintro q ⟨⟨U,mem,hq⟩,ht⟩
    exact Set.mem_iUnion.mpr ⟨⟨U,mem⟩,hq,ht⟩
  have finite := Set.finite_iUnion fun (U : T) ↦ (lines U.val (incl U.property)).1
  refine ⟨finite.subset sub,?_⟩
  calc
    (S.ncard:ℝ) ≤ ∑ U, ((points U).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype points)
    _ ≤ ∑ U : T, c*(1+B^2/planeHeight U.val) := Finset.sum_le_sum fun U _ ↦ (lines U.val (incl U.property)).2
    _ = c*((T.card:ℝ)+B^2*∑ U ∈ T, (planeHeight U)⁻¹) := by
      rw [Finset.sum_coe_sort T (fun U ↦ c*(1+B^2/planeHeight U)),← Finset.mul_sum]
      simp [div_eq_mul_inv,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by gcongr

end DimensionGrowth
