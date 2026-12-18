/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareFibreRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import Mathlib.Algebra.MvPolynomial.Funext
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.IrreduciblePolarClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalClassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.FourNormalPolarClasses
public import DimensionGrowth.Sharp.KernelSection
public import DimensionGrowth.Sharp.PolarClusters
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FourNormalPolarClasses. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel

private theorem differenceClass_packing (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c > (0:ℝ), ∀ (U : Submodule K (Vec K n)) (Y : Set (Vec K n)) (B : ℝ),
      1 ≤ B → Y ⊆ integralBox K n B → ∀ p ∈ Y,
      let P := quotientFibreSpan U Y p
      CardBound {x ∈ Y | U.mkQ x=U.mkQ p} (c*B^(finrank K P)/planeHeight P) := by
  classical
  obtain ⟨d,hd,pack⟩ := shortSubspaceBox_count latticeMinima K n
  let R := (2:ℝ)^finrank ℚ K
  have one : 1 ≤ R := one_le_pow₀ (by norm_num)
  have dp := zero_lt_one.trans_le hd
  refine ⟨d*R^n,mul_pos dp (pow_pos (zero_lt_one.trans_le one) _),?_⟩
  intro U Y B big box p hp P
  let S := {x ∈ Y | U.mkQ x=U.mkQ p}
  let f (x : Vec K n) := x-p
  have fi : Function.Injective f := fun _ _ e ↦ sub_left_inj.mp e
  have into : Set.MapsTo f S ((P : Set _) ∩ integralBox K n (R*B)) := fun x hx ↦
    ⟨Submodule.subset_span ⟨x,hx,rfl⟩,integralDifference_mem (zero_le_one.trans big) (box hx.1) (box hp)⟩
  have sat : integralBoxSpan P (R*B)=P := le_antisymm (integralBoxSpan_le ..)
    (Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩; exact Submodule.subset_span (into hx)))
  have count := pack P (R*B) (one_le_mul_of_one_le_of_one_le one big)
  dsimp only at count
  rw [sat,mul_pow] at count
  refine ⟨Set.Finite.of_injOn into fi.injOn count.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ into fi.injOn count.1)).trans (count.2.trans ?_)⟩
  rw [←mul_assoc]
  apply div_le_div_of_nonneg_right _ (Height.mulHeight_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one (P.finrank_le.trans_eq (finrank_fin_fun K))) dp.le) (pow_nonneg (zero_le_one.trans big) _)


variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def cheap (F : Poly K n) (D : Submodule K (Vec K n)) (B : ℝ) :=
  ∃ H E : Submodule K (Vec K n), E ≤ D ∧ invariantSection F H E ∧ 2 ≤ finrank K E ∧
    planeHeight E ≤ B^((finrank K E:ℝ)/2-slack)

theorem lowCount (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ c > (0:ℝ), ∀ (F : Poly K n) (D H : Submodule K (Vec K n)) (S : Set (Vec K n)) (B R : ℝ),
      SingularKernelFibres F D H 4 → 1 ≤ B → 1 ≤ R → S ⊆ zeroBox F B →
      (∀ x ∈ S, x ∉ H) → ¬cheap F D B →
      ∀ p ∈ S, ¬regularAt F D S R p → CardBound (group D S R p) (c*B^(((n:ℝ)-6)/2+slack)) := by
  obtain ⟨c,hc,pack⟩ := differenceClass_packing K n
  refine ⟨c,hc,?_⟩
  intro F D H S B R geo hb hr box out costly p hp irr
  let Y := group D S R p
  have mem : p ∈ Y := centreMem hr D hp
  let P := space D S R p
  have low (h) (hh : h ∈ P) : (hessian F h).rank ≤ 2 := by
    by_contra! high
    exact irr ⟨h,hh,high⟩
  obtain ⟨size,H',inv⟩ := geo.differences Y (fun _ h ↦ (box h.1).2) p mem (out p hp) low
  have cap : finrank K P + 6 ≤ n := size
  have width : CardBound Y (c*B^(finrank K P)/planeHeight P) :=
    (pack D Y B hb (fun _ h ↦ (box h.1).1) p mem).subset
      (fun _ h ↦ ⟨h,(Submodule.Quotient.eq D).mpr h.2.1⟩)
  have jp : 1 ≤ planeHeight P := Height.one_le_mulHeight _
  have bp : 0 < B := zero_lt_one.trans_le hb
  have ten : (10:ℝ) ≤ n := by exact_mod_cast hn
  have rank : (finrank K P:ℝ)+6 ≤ n := by exact_mod_cast cap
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

end DimensionGrowth.SharpKernel
