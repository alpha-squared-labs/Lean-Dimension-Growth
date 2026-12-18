/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourHeavyKernel
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightFullHessianTwoThirds
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightInvariantFiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLightPairCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.FiniteNormalSectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineResidualNormMiddle
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.CubicQuotientRectangle
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourHeavyMiddle
public import DimensionGrowth.Sharp.TenKernels
public import DimensionGrowth.Sharp.CubicLongKernel
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightCount
import Mathlib.Tactic

/-! Exact endpoint. Adapted from SingleLineFourHeavyMiddle. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


end DimensionGrowth.SharpKernel
namespace DimensionGrowth
open SharpFlag SharpKernel SharpHeavy SharpEight

def Claim.cubicEightTen : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ M ≥ (1:ℝ),
    sharp K 10 (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B))

theorem Result.cubicEightTen : Claim.cubicEightTen := by
  classical
  intro K _ _
  obtain ⟨A,hA,frames⟩ := quotientMonomials K 10 8
  obtain ⟨a,ha,first⟩ := tenKernel K 4 (by decide) (by decide) (by decide) (3/2) A
    (by norm_num) hA.le (by norm_num [price])
  obtain ⟨b,_,second⟩ := tenKernel K 5 (by decide) (by decide) (by decide) (5/3) A
    (by norm_num) hA.le (by norm_num [price])
  obtain ⟨c,_,third⟩ := tenKernel K 6 (by decide) (by decide) (by decide) (17/8) A
    (by norm_num) hA.le (by norm_num [price])
  obtain ⟨d,_,fourth⟩ := tenInvariant K A hA.le
  obtain ⟨q,hq,baseBound⟩ := cubicSixfold K
  have base : SharpFamily.estimate K 8 (fun _ _ ↦ True) := ⟨q,hq,fun F geo _ B hb ↦ baseBound F geo B hb⟩
  have rect := paddedRectangle latticeMinima K 10 6 (by decide) (by decide) base hA.le
    (by norm_num : (0:ℝ)≤50/19) (by norm_num)
  have light := tenLight K hA.le
  obtain ⟨v,hv,count⟩ := join (join first second) (join (join fourth third) (join rect light))
  let M := max (max a b) (max (max d c) A)
  refine ⟨M,ha.trans ((le_max_left ..).trans (le_max_left ..)),v,hv,?_⟩
  rintro F geo B two ⟨eff,cod,ht,free⟩
  have shrink {r : ℝ} (le : r≤M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  obtain ⟨G,w,frame⟩ := frames F geo eff
  have ⟨L,sur,values,weights,_,_⟩ := frame
  let σ := Tuple.sort w
  let u := w ∘ σ
  have ord : Monotone u := Tuple.monotone_sort w
  have gg := surjectiveQuotient_geoForm L sur geo values
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have gc := (singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod
  have double := eightWeight_noDoubleBoundary gg gc weights
  change u 1+2*u 2≤1 at double
  have mid : u 0+2*u 3 ≤ 1 := by
    by_contra! bad
    have original : normalWeights (geometric G) w := by
      refine ⟨weights.1,fun a ha ↦ weights.2 a ?_⟩
      simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha
    obtain ⟨D,dim,inside⟩ := eightWeighted_singularFiveSpace (gg.1.map _) original bad
    have le := affineDim_mono inside
    obtain ⟨d,sd,cd⟩ := gc
    unfold geometric at sd
    rw [subspace_affineDim,dim,sd] at le
    have dimle : 5 ≤ d := by exact_mod_cast le
    omega

  have pos : 0 ≤ u 0 := (weights.1 _).1
  apply count F geo B two
  by_cases up : 1 < u 0 + 2*u 4
  · refine Or.inl (Or.inl ⟨eff,cod,ht,shrink ((le_max_left ..).trans (le_max_left ..)),G,w,frame,?_,up⟩)
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    change u 0+u 1+u 2+u 3≤3/2
    linarith only [mid,double,ord (by decide : (1:Fin 8) ≤ 2),ord (by decide : (2:Fin 8) ≤ 3)]
  have four := le_of_not_gt up
  have sum : u 0+u 1+u 2+u 3+u 4 ≤ 5/3 := by
    linarith only [four,double,ord (by decide : (1:Fin 8) ≤ 2),ord (by decide : (3:Fin 8) ≤ 4)]
  by_cases heavy : 1/2 < u 5
  · refine Or.inl (Or.inr ⟨eff,cod,ht,shrink ((le_max_right ..).trans (le_max_left ..)),G,w,frame,?_,?_⟩)
    · simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add];exact sum
    · change 1 < u 0+2*u 5
      linarith only [pos,heavy]
  right
  by_cases big : 1 < 2*u 1+u 5
  · refine Or.inl (Or.inl ⟨cod,ht,shrink (((le_max_left ..).trans (le_max_left ..)).trans (le_max_right ..)),
      G,w,frame,big,?_⟩)
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    exact sum.trans (by norm_num)
  have three := le_of_not_gt big
  by_cases large : 1/2 < u 6
  · refine Or.inl (Or.inr ⟨eff,cod,ht,shrink (((le_max_right ..).trans (le_max_left ..)).trans (le_max_right ..)),
      G,w,frame,?_,?_⟩)
    · simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
      change u 0+u 1+u 2+u 3+u 4+u 5 ≤ 17/8
      linarith only [four,three,double,le_of_not_gt heavy,ord (by decide : (3:Fin 8) ≤ 4)]
    · change 1 < u 0+2*u 6
      linarith only [pos,large]
  right
  have freeA := shrink ((le_max_right _ A).trans (le_max_right ..))
  by_cases small : (∑ i : Fin 6,w (Tuple.sort w (Fin.natAdd 2 i)))≤50/19
  · have val := weights.1 (Tuple.sort w 1)
    exact Or.inl ⟨ht,freeA,G,w,_,frame,val.1,val.2,(eightWeight_paddedSecond w).le.trans small⟩
  exact Or.inr ⟨eff,cod,ht,freeA,G,w,frame,four,three,lt_of_not_ge small,le_of_not_gt large⟩

end DimensionGrowth
