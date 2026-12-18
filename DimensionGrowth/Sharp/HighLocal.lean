/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveDifferenceClasses
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelCount
public import DimensionGrowth.Sharp.KernelFibres
public import DimensionGrowth.Sharp.BinarySpace
import all DimensionGrowth.Sharp.LowClusters
import Mathlib.Tactic

/-! Exact endpoint. Adapted from PlaneConicFiveKernelCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


open SharpNear

def cost (k : ℕ) : ℝ := if k = 4 then 0 else ((k:ℝ)-2)/2+slack

theorem smallGroup (K : Type) [Field K] [NumberField K] (k : ℕ) (hk : 4 ≤ k) :
    ∃ c > (0:ℝ), ∀ (F : Poly K 10) (D : Submodule K (Vec K 10)) (S : Set (Vec K 10)) (B R : ℝ),
      effective F = 8 → 1 ≤ B → 1 ≤ R → S ⊆ zeroBox F B → shortFree F R → ¬cheap F D B →
      ∀ p ∈ S, finrank K (space D S R p ⊔ kernelSpace F : Submodule K _) + 2 ≤ k →
        (∃ H, invariantSection F H (space D S R p)) → CardBound (group D S R p) (c*B^(cost k)) := by
  obtain ⟨c,hc,pack⟩ := differenceClass_packing K 10
  refine ⟨max c 1,hc.trans_le (le_max_left ..),?_⟩
  rintro F D S B R eff hb hr box free costly p hp cap ⟨H',inv⟩
  let Y := group D S R p
  have mem : p ∈ Y := centreMem hr D hp
  let P := space D S R p
  have bp : 0 < B := zero_lt_one.trans_le hb
  by_cases four : k=4
  · have eq : kernelSpace F = P ⊔ kernelSpace F := by
      apply Submodule.eq_of_le_of_finrank_le le_sup_right
      rw [kernelDim eff]
      exact Nat.le_of_add_le_add_right (cap.trans_eq four)
    have subset : Y ⊆ {p} := by
      intro x hx
      have inP : x-p ∈ P := Submodule.subset_span ⟨x,⟨hx,(Submodule.Quotient.eq D).mpr hx.2.1⟩,rfl⟩
      have inV : x-p ∈ kernelSpace F := eq ▸ (show x-p ∈ P ⊔ kernelSpace F from (le_sup_left : P ≤ P ⊔ kernelSpace F) inP)
      exact sub_eq_zero.mp (free _ ⟨kernelIff.mp inV,hx.2.2⟩)
    have point : CardBound ({p} : Set (Vec K 10)) 1 := ⟨Set.finite_singleton _,by simp⟩
    exact (point.subset subset).weaken (by simpa [cost,four] using (le_max_right c 1))
  have limit : finrank K P + 2 ≤ k := (Nat.add_le_add_right
    (Submodule.finrank_mono (le_sup_left : P ≤ P ⊔ kernelSpace F)) _).trans cap
  suffices bound : CardBound Y (c*B^(((k:ℝ)-2)/2+slack)) by
    apply bound.weaken
    rw [cost,if_neg four]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
  have width : CardBound Y (c*B^(finrank K P)/planeHeight P) :=
    (pack D Y B hb (fun _ h ↦ (box h.1).1) p mem).subset
      (fun _ h ↦ ⟨h,(Submodule.Quotient.eq D).mpr h.2.1⟩)
  have jp : 1 ≤ planeHeight P := Height.one_le_mulHeight _
  have ten : (4:ℝ) ≤ k := by exact_mod_cast hk
  have rank : (finrank K P:ℝ)+2 ≤ k := by exact_mod_cast limit
  apply width.weaken
  rw [←Real.rpow_natCast, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  by_cases big : 2 ≤ finrank K P
  · have large : B^((finrank K P:ℝ)/2-slack) ≤ planeHeight P :=
      le_of_not_gt (fun h ↦ costly ⟨H',P,spaceSub D S R p,inv,big,h.le⟩)
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) large).trans
    rw [← Real.rpow_sub bp]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  · have few : (finrank K P:ℝ) ≤ 1 := by exact_mod_cast (show finrank K P ≤ 1 by omega)
    exact (div_le_self (by positivity) jp).trans (Real.rpow_le_rpow_of_exponent_le hb
      (by unfold slack; linarith))


theorem totalExponent {B c d f : ℝ} {k : ℕ} (lo : 4 ≤ k) (hi : k ≤ 6) (hb : 1 ≤ B)
    (hc : 0 < c) (hd : 0 < d) (hf : 0 < f) :
    c*B^(price k)*B^(10-k)*(f*(B/B^(1-1/200:ℝ))^k)*(d*B^(cost k)) ≤ c*d*f*B^((10:ℝ)-2) := by
  have bp := zero_lt_one.trans_le hb
  have ratio : B/B^(1-1/200:ℝ) = B^(1/200:ℝ) := by
    calc
      _ = B^(1:ℝ)/B^(1-1/200:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_sub bp]; ring_nf
  rw [ratio,←Real.rpow_mul_natCast bp.le,←Real.rpow_natCast B (10-k)]
  calc
    _ = c*d*f*(B^(price k)*B^((10-k:ℕ):ℝ)*B^(1/200*(k:ℝ))*B^(cost k)) := by ring
    _ ≤ _ := by
      rw [←Real.rpow_add bp,←Real.rpow_add bp,←Real.rpow_add bp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb
        (by interval_cases k <;> norm_num [price,cost,slack])) (by positivity)

end DimensionGrowth.SharpKernel
