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

/-! In ten original coordinates the strictly heavy four-output branch
always fits either the effective rectangle or the original singular-space count. -/
public noncomputable section
namespace DimensionGrowth

/-- Padding at the second smallest weight removes precisely the two
smallest sides of the eight-variable volume budget. -/
theorem eightWeight_paddedSecond (w : Vec ℝ 8) :
    let σ := Tuple.sort w
    (∑ i,max (w i) (w (σ 1)))-2*w (σ 1)=∑ i : Fin 6,w (σ (Fin.natAdd 2 i)) := by
  intro σ
  let u := w ∘ σ
  have ord : Monotone u := Tuple.monotone_sort w
  rw [←Equiv.sum_comp σ (fun i ↦ max (w i) (w (σ 1))),Fin.sum_univ_add (a:=2) (b:=6)]
  have top (i : Fin 6) : w (σ 1)≤w (σ (Fin.natAdd 2 i)) := ord (show (1:Fin 8)≤Fin.natAdd 2 i from by change 1≤2+i.val;omega)
  simp_rw [max_eq_left (top _)]
  rw [Fin.sum_univ_two]
  change max (u 0) (u 1)+max (u 1) (u 1)+_ - 2*u 1=_
  rw [max_eq_right (ord (show (0:Fin 8)≤1 by decide)),max_self]; ring

/-- The four-output arithmetic frames left in ten original coordinates. -/
@[expose] def singleLineFourTenRemaining (K : Type) [Field K] [NumberField K] (J A D M : ℝ) : Family K 10 :=
  fun F B ↦ singleLineRankOneModel 4 F ∧
      B^(2/3:ℝ)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      largeNormSubspaces 8 F B J ∧ ¬smallSingularFourSpace F (D*B) ∧
      ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧
        w (Tuple.sort w 0)+2*w (Tuple.sort w 4)≤1 ∧
        2*w (Tuple.sort w 1)+w (Tuple.sort w 5)≤1 ∧
        1/2<w (Tuple.sort w 6) ∧
        50/19<∑ i : Fin 6,w (Tuple.sort w (Fin.natAdd 2 i))

/-- After counting the small singular spaces and the invariant sections
over the ground field, the remaining frames obey both weight inequalities
and exceed the six-side rectangular budget. -/
theorem singleLineFourTen_iff_nonheavyMiddle (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (J : ℝ) (hJ : 1≤J) : singleLineFourTenCount K ↔
    ∀ A ≥ (1:ℝ), ∀ D ≥ (1:ℝ), ∃ M≥(1:ℝ), withEpsilon K 10 (singleLineFourTenRemaining K J A D M) := by
  rw [singleLineFourTenCount_iff_largeNormSubspaces seven K J hJ]
  constructor
  · rintro ⟨M,mo,count⟩ A _ D _
    refine ⟨M,mo,fun ε pos ↦ ?_⟩
    obtain ⟨C,pc,result⟩ := count ε pos
    refine ⟨C,pc,?_⟩
    rintro F geo B two ⟨sh,lo,hi,fr,norm,_⟩
    exact result F geo B two ⟨sh,(Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤B)
      (by norm_num : (4/7:ℝ)≤2/3)).trans_lt lo,hi,fr,norm⟩
  intro other
  obtain ⟨A,ao,frames⟩ := quotientMonomials K 10 8
  obtain ⟨D,du,alternative⟩ := singleLineFour_heavyKernelOrRectangle K 10 A ao.le
  obtain ⟨M,mo,rest⟩ := other A ao.le D du
  obtain ⟨T,_,small⟩ := singleLine_smallSpaceProjective K 10 4 0 (by decide) D du
  have base : withEpsilon K 8 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (d:=6) (cubicSixfolds_proved K 7 ε ep)
  have rect := cubicQuotient_paddedRectangle rectangularCone_of_commonWidths latticeMinima K 10 6
    (by decide) (by decide) base ao.le (by norm_num : 0≤(50/19:ℝ)) (by norm_num)
  obtain ⟨U,_,bottom⟩ := eightFullHessian_ten_twoThirds K
  obtain ⟨V,_,invariant⟩ := eightWeight_invariantFiveCount K A ao.le
  have binary := eightWeight_atMostOneHeavy K ao.le
  let E := max (max M (max T A)) (max U V)
  have grow : max M (max T A)≤E := le_max_left ..
  refine ⟨E,mo.trans ((le_max_left ..).trans grow),fun ε pos ↦ ?_⟩
  obtain ⟨C,pc,count⟩ := ((rect.union small).union (bottom.union (invariant.union (binary.union rest)))) ε pos
  refine ⟨C,pc,?_⟩
  rintro F geo B big ⟨rankOne,_,upper,free,norm⟩
  have shape : singleLineFiniteModel 4 F := by
    obtain ⟨Q,model,line,gen,fib,_⟩ := rankOne
    exact ⟨Q,model,line,gen,fib⟩
  have rank : effective F=8 := by
    obtain ⟨Q,model,_,gen,_⟩ := shape
    exact genericallyFiniteNormal_effective geo.1 Q model gen
  have shrink {a : ℝ} (le : a≤E) : shortFree F (a*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  have bo : 1≤B := by linarith
  obtain ⟨G,w,frame⟩ := frames F geo rank
  apply count F geo B big
  by_cases cheap : (∑ i : Fin 6,w (Tuple.sort w (Fin.natAdd 2 i)))≤50/19
  · have val := frame.choose_spec.2.2.1.1 (Tuple.sort w 1)
    exact Or.inl (Or.inl ⟨upper.le,shrink ((le_max_right T A).trans ((le_max_right ..).trans grow)),G,w,_,frame,val.1,val.2,
      (eightWeight_paddedSecond w).le.trans cheap⟩)
  by_cases lowSpace : smallSingularFourSpace F (D*B)
  · exact Or.inl (Or.inr ⟨shape,upper.le.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ)≤1)).trans_eq
      (Real.rpow_one _)),shrink ((le_max_left T A).trans ((le_max_right ..).trans grow)),lowSpace⟩)
  have light : w (Tuple.sort w 0)+2*w (Tuple.sort w 4)≤1 := le_of_not_gt fun heavy ↦
    (alternative B geo shape frame big upper.le heavy).elim cheap lowSpace
  right
  by_cases lo : coeffHeight F≤B^(2/3:ℝ)
  · obtain ⟨Q,model,_,finite,_⟩ := shape
    obtain ⟨x,_,hess⟩ := Q.genericallyFinite_sectionHessian (geo.1.map _) model finite 0
    exact Or.inl ⟨rank,⟨x,hess⟩,lo,shrink ((le_max_left U V).trans (le_max_right ..))⟩
  right
  let u := w ∘ Tuple.sort w
  change u 0+2*u 4≤1 at light
  by_cases three : 2*u 1+u 5≤1
  · right
    by_cases pair : 1/2<u 6
    · exact Or.inr ⟨rankOne,lt_of_not_ge lo,upper,shrink ((le_max_left ..).trans grow),norm,lowSpace,G,w,frame,
        light,three,pair,lt_of_not_ge cheap⟩
    exact Or.inl ⟨rank,singleLineSmallFibres_singularCodim (f:=4) shape,upper.le,
      shrink ((le_max_right T A).trans ((le_max_right ..).trans grow)),G,w,frame,light,three,lt_of_not_ge cheap,le_of_not_gt pair⟩
  have normal : ¬singularCodim F 1 := by
    obtain ⟨i,di,hi⟩ := singleLineSmallFibres_singularCodim (f:=4) shape
    rintro ⟨j,dj,hj⟩
    have eq : i=j := by exact_mod_cast di.symm.trans dj
    omega
  refine Or.inl ⟨normal,upper.le,shrink ((le_max_right U V).trans (le_max_right ..)),G,w,frame,lt_of_not_ge three,?_⟩
  have ord : Monotone u := Tuple.monotone_sort w
  have zero : 0≤u 0 := (frame.choose_spec.2.2.1.1 _).1
  simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
  change u 0+u 1+u 2+u 3+u 4≤2
  linarith only [light,zero,ord (by decide : (1:Fin 8)≤4),ord (by decide : (2:Fin 8)≤4),
    ord (by decide : (3:Fin 8)≤4)]

end DimensionGrowth
