/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.FiniteNormalSectionHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.FullHessianWidthCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveWidthCount
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The four-output number-field assertion of `Claim.singleLineSmallFibers` reduces to the middle
height interval in ten original coordinates. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth

@[expose] def singleLineFiniteModel {K : Type} [Field K] {n : ℕ} (f : ℕ) (F : Poly K n) : Prop :=
  geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1)

/-- The only four-output box still needed has two long vertex directions
and coefficient height strictly between the two stated cutoffs. -/
@[expose] def singleLineFourTenCount (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singleLineFiniteModel 4 F ∧
    B^(4/7:ℝ)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B))

theorem singleLineFour_iff_ten (seven : Claim.cubicSevenfolds) (K : Type) [Field K]
  [NumberField K] :
    (∀ n,withEpsilon K n (fun F _ ↦ singleLineFiniteModel 4 F)) ↔ singleLineFourTenCount K := by
  constructor
  · exact fun all ↦ ⟨1,le_rfl,(all 10).monoFamily fun _ _ _ h ↦ h.1⟩
  rintro ⟨D,_,middle⟩ n
  have eff {m} {F : Poly K m} (geo : geoForm 3 F) (shape : singleLineFiniteModel 4 F)
    : effective F=8 := by
    obtain ⟨Q,model,_,gen,_⟩ := shape
    exact genericallyFiniteNormal_effective geo.1 Q model gen
  by_cases low : n<8
  · intro ε _
    refine ⟨1,one_pos,?_⟩
    intro F geo _ _ shape
    have size := (eff geo shape).symm.le.trans (effective_le_variables F)
    omega
  by_cases eight : n=8
  · subst n
    have base : withEpsilon K 8 (fun _ _ ↦ True) := fun ε h ↦ cubicEstimate_of_variety
      (cubicSixfolds_proved K 7 ε h)
    exact base.monoFamily fun _ _ _ _ ↦ trivial
  let cond (M : NormalForms (Alg K) 4 4) := singleLine M.base ∧ M.genericallyFinite ∧
    ∀ y≠0,affineDim (M.fiber y)≤1
  let P (G : Poly K 8) := effective G=8 ∧ geomNormal G 4 4 cond
  obtain ⟨j,rfl⟩ : ∃ j,n=8+j := ⟨n-8,by omega⟩
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε h ↦ cubicEstimate_of_variety (seven K 8 ε h)
  apply (fixedFamilyInduction K 8 1 P (by decide) (base.monoFamily fun _ _ _ _ ↦ trivial) ?_ j
    (by omega)).monoFamily
  · exact fun F _ geo shape ↦ (geomNormal_effectivePresentation cond F).mp ⟨eff geo shape,shape⟩
  intro a ha
  let N := 8+a+1
  have lo : 10≤N := by dsimp [N];omega
  have shortBoxes : ∃ M≥(1:ℝ),withEpsilon K N (fun F B ↦ singleLineFiniteModel 4 F ∧ shortFree F
    (M*B)) := by
    by_cases large : 12≤N
    · obtain ⟨A,one,count⟩ := eightEffective_largeAmbient_shortFree boxesAndGrid_proved K N large
      refine ⟨A,one,((strongCoefficientCutoff_proved K N).union count).monoFamily ?_⟩
      rintro F B geo ⟨shape,free⟩
      by_cases high : B^(19/25:ℝ)≤coeffHeight F
      · exact Or.inl ⟨by omega,high⟩
      exact Or.inr ⟨eff geo shape,le_of_not_ge high,free⟩
    obtain ⟨A,one,small⟩ := eightEffective_fullHessian_shortFree_atHeight K N lo (by omega)
    let R := max A D
    refine ⟨R,one.trans (le_max_left ..),?_⟩
    have rank {m} {F : Poly K m} (geo : geoForm 3 F) (shape : singleLineFiniteModel 4 F) :
        ∃ x,8≤(hessian (geometric F) x).rank := by
      obtain ⟨Q,model,_,gen,_⟩ := shape
      obtain ⟨x,_,hr⟩ := Q.genericallyFinite_sectionHessian (geo.1.map _) model gen 0
      exact ⟨x,hr⟩
    rcases (show N=10 ∨ N=11 by omega) with ten|eleven
    · rw [ten] at small ⊢
      intro ε pos
      obtain ⟨C,cp,count⟩ :=
        (((strongCoefficientCutoff_proved K 10).union small).union middle) ε pos
      refine ⟨C,cp,?_⟩
      rintro F geo B two ⟨shape,free⟩
      apply count F geo B two
      have shrink {c : ℝ} (le : c≤R) : shortFree F (c*B) := fun v hv ↦ free v
        ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
      by_cases high : B^(19/25:ℝ)≤coeffHeight F
      · exact Or.inl (Or.inl ⟨by decide,high⟩)
      by_cases lower : coeffHeight F≤B^(4/7:ℝ)
      · exact Or.inl (Or.inr ⟨eff geo shape,rank geo shape,by convert lower using 2 <;>
        norm_num,shrink (le_max_left ..)⟩)
      exact Or.inr ⟨shape,lt_of_not_ge lower,lt_of_not_ge high,shrink (le_max_right ..)⟩
    · rw [eleven] at small ⊢
      intro ε pos
      obtain ⟨C,cp,count⟩ := ((strongCoefficientCutoff_proved K 11).union small) ε pos
      refine ⟨C,cp,?_⟩
      rintro F geo B two ⟨shape,free⟩
      apply count F geo B two
      by_cases high : B^(19/25:ℝ)≤coeffHeight F
      · exact Or.inl ⟨by decide,high⟩
      refine Or.inr ⟨eff geo shape,rank geo shape,(le_of_not_ge high).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)),?_⟩
      exact fun v hv ↦ free v ⟨hv.1,hv.2.1,fun i w ↦
        (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith))⟩
  obtain ⟨A,one,count⟩ := shortBoxes
  refine ⟨A,zero_lt_one.trans_le one,count.monoFamily ?_⟩
  exact fun F _ _ h ↦ ⟨((geomNormal_effectivePresentation cond F).mpr h.1).2,h.2⟩

end DimensionGrowth
