/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LineAndPointsGenericFinite
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearEpsilonParents
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearEpsilonParents
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineMiddle
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourMiddle
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteTwelveCount
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourCount
import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilHessianCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightFullHessianTwoThirds
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveWidthCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineQuotientCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineEightHessianWidth
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.SmallCubicCones
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! Original-height estimates for the four- and five-output part of the count with a base line and
isolated points used by the maximal linear component in the count for a maximal linear singular
component. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

abbrev linePointSystem {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f) :=
  lineAndPoints M.base ∨ (singleLine M.base ∧ M.genericallyFinite)

theorem linePointSystem_genericallyFinite {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {f : ℕ} (M : NormalForms k 4 f) (many : 4≤f) (shape : linePointSystem M) : M.genericallyFinite :=
  shape.elim (lineAndPoints_genericallyFinite M many) And.right

/-- Both conclusions concern the original cubic and allow all vertex coordinates. -/
theorem linePointSystem_originalRanks {K : Type} [Field K] [CharZero K] {n f : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (many : 4≤f) (shape : geomNormal F 4 f linePointSystem) :
    effective F=f+4 ∧ ∃ x,eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank := by
  obtain ⟨M,model,base⟩ := shape
  have gen := linePointSystem_genericallyFinite M many base
  exact ⟨genericallyFiniteNormal_effective hom M model gen,M.genericallyFinite_sectionHessian
    (hom.map _) model gen ⟨0,by omega⟩⟩

/-- For five outputs, the entire twelve-coordinate middle interval is counted,
including a nonempty set of isolated geometric base points. -/
theorem linePoints_fiveTwelve_middle (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 12 (fun F ↦ geomNormal F 4 5 linePointSystem) 4 :=
  fiveSingleLineFinite_twelve_of_hessianWitness K _
    (fun geo h ↦ (linePointSystem_originalRanks geo.1 (by decide) h).1)
    (fun geo h ↦ (linePointSystem_originalRanks geo.1 (by decide) h).2)

/-- In ten original coordinates a short vertex descends directly to a sevenfold.
Thus the low and high coefficient ranges include every original vertex lattice. -/
theorem linePointSystems_ten_lowOrHigh (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] :
    withEpsilon K 10 (fun F B ↦
      (geomNormal F 4 4 linePointSystem ∧ coeffHeight F≤B^(2/3:ℝ)) ∨
      (geomNormal F 4 5 linePointSystem ∧ coeffHeight F≤B^(1/4:ℝ)) ∨ B^(19/25:ℝ)≤coeffHeight F) := by
  obtain ⟨D,d,four⟩ := eightFullHessian_ten_twoThirds K
  obtain ⟨A,_,five⟩ := nineEffective_eightHessian_shortFree_atHeight K 10 (by decide) (by decide)
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (seven K 8 ε ep)
  have short := cubicCount_of_shortVertexLine 9 (by decide) base (max D A)
    (zero_lt_one.trans_le (d.trans (le_max_left ..)))
  intro ε ep
  obtain ⟨C,pos,count⟩ := ((strongCoefficientCutoff_proved K 10).union (short.union (four.union five))) ε ep
  refine ⟨C,pos,?_⟩
  intro F geo B two h
  apply count F geo B two
  by_cases free : shortFree F (max D A*B)
  · have shrink {c : ℝ} (le : c≤max D A) : shortFree F (c*B) := fun v hv ↦ free v
      ⟨hv.1,hv.2.1,fun j w ↦ (hv.2.2 j w).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
    rcases h with small|small|big
    · obtain ⟨eff,x,_,rk⟩ := linePointSystem_originalRanks geo.1 (by decide) small.1
      exact Or.inr (Or.inr (Or.inl ⟨eff,⟨x,rk⟩,small.2,shrink (le_max_left ..)⟩))
    · obtain ⟨eff,x,_,rk⟩ := linePointSystem_originalRanks geo.1 (by decide) small.1
      refine Or.inr (Or.inr (Or.inr ⟨eff,⟨x,rk⟩,?_,shrink (le_max_right ..)⟩))
      convert small.2 using 2; norm_num
    · exact Or.inl ⟨by decide,big⟩
  · exact Or.inr (Or.inl free)

/-- At four outputs the small-fibre single line is already counted. At five
outputs the single line is the independent input `Claim.fiveOutputsOneLine`. -/
@[expose] def linePointsFourMiddle : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ singularCodim F 3 ∧ geomNormal F 4 4 linePointSystem ∧
    ¬singleLineFiniteModel 4 F ∧ B^(2/3:ℝ)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B))

@[expose] def linePointsFiveMiddle : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  10≤n → n≤11 → fiveSingleLineMiddleCount K n (fun F ↦ geomNormal F 4 5 (fun Q ↦ lineAndPoints Q.base) ∧
    ¬geomNormal F 4 5 (fun Q ↦ singleLine Q.base)) 4

private theorem linePoints_fourFree (seven : Claim.cubicSevenfolds) (middle : linePointsFourMiddle)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (lo : 10≤n) :
    ∃ R≥(1:ℝ),withEpsilon K n (fun F B ↦
      (singularCodim F 3 ∧ geomNormal F 4 4 linePointSystem) ∧ shortFree F (R*B)) := by
  by_cases ten : n=10
  · subst n
    obtain ⟨D,d,low⟩ := eightFullHessian_ten_twoThirds K
    obtain ⟨M,_,mid⟩ := middle K
    refine ⟨max D M,d.trans (le_max_left ..),?_⟩
    intro ε ep
    obtain ⟨C,pos,count⟩ := ((((strongCoefficientCutoff_proved K 10).union low).union
      (singleLineFourFinite_count seven K 10)).union mid) ε ep
    refine ⟨C,pos,?_⟩
    rintro F geo B two ⟨⟨cod,shape⟩,free⟩
    have shrink {c : ℝ} (h : c≤max D M) : shortFree F (c*B) := fun x hx ↦ free x
      ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
    apply count F geo B two
    by_cases big : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl (Or.inl (Or.inl ⟨by decide,big⟩))
    by_cases cheap : coeffHeight F≤B^(2/3:ℝ)
    · obtain ⟨eff,x,_,rk⟩ := linePointSystem_originalRanks geo.1 (by decide) shape
      exact Or.inl (Or.inl (Or.inr ⟨eff,⟨x,rk⟩,cheap,shrink (le_max_left ..)⟩))
    by_cases small : singleLineFiniteModel 4 F
    · exact Or.inl (Or.inr small)
    exact Or.inr ⟨cod,shape,small,lt_of_not_ge cheap,lt_of_not_ge big,shrink (le_max_right ..)⟩
  by_cases eleven : n=11
  · subst n
    obtain ⟨M,one,count⟩ := fullHessian_elevenShortFree K
    refine ⟨M,one,count.monoFamily ?_⟩
    rintro F _ geo ⟨⟨_,shape⟩,free⟩
    obtain ⟨eff,x,_,rk⟩ := linePointSystem_originalRanks geo.1 (by decide) shape
    exact ⟨eff,⟨x,rk⟩,free⟩
  obtain ⟨D,d,low⟩ := eightEffective_largeAmbient_shortFree boxesAndGrid_proved K n (by omega)
  refine ⟨D,d,((strongCoefficientCutoff_proved K n).union low).monoFamily ?_⟩
  rintro F B geo ⟨⟨_,shape⟩,free⟩
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,big⟩
  exact Or.inr ⟨(linePointSystem_originalRanks geo.1 (by decide) shape).1,le_of_not_ge big,free⟩

private theorem linePoints_fiveFree (single : Claim.fiveOutputsOneLine) (middle : linePointsFiveMiddle)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (lo : 10≤n) :
    ∃ R≥(1:ℝ),withEpsilon K n (fun F B ↦
      (singularCodim F 3 ∧ geomNormal F 4 5 linePointSystem) ∧ shortFree F (R*B)) := by
  by_cases hi : n≤12
  · have remaining : fiveSingleLineMiddleCount K n (fun F ↦ geomNormal F 4 5 linePointSystem) 4 := by
      by_cases tw : n=12
      · exact tw ▸ linePoints_fiveTwelve_middle K
      obtain ⟨M,one,mid⟩ := middle K n lo (by omega)
      refine ⟨M,one,((single K n).union mid).monoFamily ?_⟩
      rintro F B geo ⟨cod,⟨Q,model,base⟩,lower,upper,free⟩
      by_cases line : geomNormal F 4 5 (fun Q ↦ singleLine Q.base)
      · exact Or.inl ⟨cod,line⟩
      exact Or.inr ⟨cod,⟨⟨Q,model,base.resolve_right (fun h ↦ line ⟨Q,model,h.1⟩)⟩,line⟩,lower,upper,free⟩
    obtain ⟨D,d,low⟩ := nineEffective_eightHessian_shortFree_atHeight K n lo hi
    obtain ⟨M,_,mid⟩ := remaining
    refine ⟨max D M,d.trans (le_max_left ..),?_⟩
    intro ε ep
    obtain ⟨C,pos,count⟩ := (((strongCoefficientCutoff_proved K n).union low).union mid) ε ep
    refine ⟨C,pos,?_⟩
    rintro F geo B two ⟨⟨cod,shape⟩,free⟩
    have shrink {c : ℝ} (h : c≤max D M) : shortFree F (c*B) := fun x hx ↦ free x
      ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
    apply count F geo B two
    by_cases big : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl (Or.inl ⟨by omega,big⟩)
    by_cases cheap : coeffHeight F≤B^(((n-9:ℕ):ℝ)/4)
    · obtain ⟨eff,x,_,rk⟩ := linePointSystem_originalRanks geo.1 (by decide) shape
      exact Or.inl (Or.inr ⟨eff,⟨x,rk⟩,cheap,shrink (le_max_left ..)⟩)
    exact Or.inr ⟨cod,shape,lt_of_not_ge cheap,lt_of_not_ge big,shrink (le_max_right ..)⟩
  obtain ⟨D,d,low⟩ := nineVariable_largeAmbient_shortFree boxesAndGrid_proved K n (by omega)
  refine ⟨D,d,((strongCoefficientCutoff_proved K n).union low).monoFamily ?_⟩
  rintro F B geo ⟨⟨_,shape⟩,free⟩
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,big⟩
  exact Or.inr ⟨(linePointSystem_originalRanks geo.1 (by decide) shape).1,le_of_not_ge big,free⟩

/-- Induction through arbitrary original vertices preserves any fixed subfamily of line systems. -/
theorem linePoint_subfamily_allHeights (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (f : ℕ) (lo : 4≤f) (hi : f≤5)
    (P₀ : NormalForms (Alg K) 4 f → Prop) (sub : ∀ M,P₀ M → linePointSystem M)
    (short : ∀ n,10≤n → ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (singularCodim F 3 ∧ geomNormal F 4 f P₀) ∧ shortFree F (M*B))) (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 f P₀) := by
  have forget {s} {F : Poly K s} : geomNormal F 4 f P₀ → geomNormal F 4 f linePointSystem := by
    rintro ⟨M,model,h⟩
    exact ⟨M,model,sub M h⟩
  let P (G : Poly K (f+4)) := (effective G=f+4 ∧ geomNormal G 4 f P₀) ∧ singularCodim G 3
  let family (s : ℕ) (F : Poly K s) := ∃ G : Poly K (f+4),P G ∧ presents F (fun x ↦ eval x G)
  have eq {s} (F : Poly K s) (geo : geoForm 3 F) :
      (singularCodim F 3 ∧ geomNormal F 4 f P₀) ↔ family s F := by
    constructor
    · rintro ⟨cod,shape⟩
      obtain ⟨G,hG,L,onto,values⟩ := (geomNormal_effectivePresentation P₀ F).mp
        ⟨(linePointSystem_originalRanks geo.1 lo (forget shape)).1,shape⟩
      exact ⟨G,⟨hG,((surjectiveQuotient_singularGeometry L onto geo values).1 3).mp cod⟩,L,onto,values⟩
    rintro ⟨G,⟨full,cod⟩,L,onto,values⟩
    exact ⟨((surjectiveQuotient_singularGeometry L onto geo values).1 3).mpr cod,
      ((geomNormal_effectivePresentation P₀ F).mpr ⟨G,full,L,onto,values⟩).2⟩
  by_cases low : n<8
  · intro ε _
    refine ⟨1,one_pos,?_⟩
    rintro F geo B two ⟨_,shape⟩
    have rk := (linePointSystem_originalRanks geo.1 lo (forget shape)).1
    have cap := effective_le_variables F
    omega
  by_cases eight : n=8
  · subst n
    have all : withEpsilon K 8 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (cubicSixfolds_proved K 7 ε ep)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  let b := 9-(f+4)
  have nine : f+4+b=9 := by dsimp [b];omega
  have start : withEpsilon K (f+4+b) (fun F _ ↦ family _ F) := by
    rw [nine]
    have all : withEpsilon K 9 (fun _ _ ↦ True) := fun ε ep ↦ cubicEstimate_of_variety (seven K 8 ε ep)
    exact all.monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨j,rfl⟩ : ∃ j,n=f+4+j := ⟨n-(f+4),by omega⟩
  refine ((fixedFamilyInduction K (f+4) b P (by omega) start ?_ j (by omega))).monoFamily
    (fun F _ geo h ↦ (eq F geo).mp h)
  intro a large
  obtain ⟨M,one,count⟩ := short (f+4+a+1) (by omega)
  exact ⟨M,zero_lt_one.trans_le one,count.monoFamily fun F _ geo h ↦ ⟨(eq F geo).mpr h.1,h.2⟩⟩

private theorem linePoint_allHeights (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (f : ℕ) (lo : 4≤f) (hi : f≤5)
    (short : ∀ n,10≤n → ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (singularCodim F 3 ∧ geomNormal F 4 f linePointSystem) ∧ shortFree F (M*B))) (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 f linePointSystem) :=
  linePoint_subfamily_allHeights seven K f lo hi linePointSystem (fun _ h ↦ h) short n

/-- With sevenfolds and `Claim.fiveOutputsOneLine`, the exact `Claim.lineAndIsolatedPoints`
contribution needed for `Claim.maximalLinearComponent` is equivalent to three intermediate ranges
in the original number-field box. No isolated base point or coefficient plane needs to descend to
the ground field. -/
theorem maximalLinearLinePoints_iff_originalRanges (seven : Claim.cubicSevenfolds)
    (single : Claim.fiveOutputsOneLine) :
    maximalLinearLinePointsEpsilon ↔ linePointsFourMiddle ∧ linePointsFiveMiddle := by
  constructor
  · intro all
    constructor
    · intro K _ _
      refine ⟨1,le_rfl,(all K 10).monoFamily ?_⟩
      exact fun F _ _ h ↦ ⟨h.1,4,h.2.1.choose,h.2.1.choose_spec.1,by decide,by decide,h.2.1.choose_spec.2⟩
    · intro K _ _ n _ _
      refine ⟨1,le_rfl,(all K n).monoFamily ?_⟩
      rintro F _ _ ⟨cod,⟨⟨Q,model,points⟩,_⟩,_⟩
      exact ⟨cod,5,Q,model,by decide,by decide,Or.inl points⟩
  rintro ⟨four,five⟩ K _ _ n
  have c4 := linePoint_allHeights seven K 4 (by decide) (by decide) (linePoints_fourFree seven four K) n
  have c5 := linePoint_allHeights seven K 5 (by decide) (by decide) (linePoints_fiveFree single five K) n
  apply (c4.union c5).monoFamily
  rintro F _ _ ⟨cod,f,M,model,lo,hi,shape⟩
  rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
  · exact Or.inl ⟨cod,M,model,shape⟩
  · exact Or.inr ⟨cod,M,model,shape⟩

/-- The geometric singular plane bound supplies the count for six outputs. At seven or more
outputs the full base-line system has exactly seven outputs and the previously counted single base
line. The line-and-isolated-points case therefore has the same three original-height residual
counts. -/
theorem lineAndIsolatedPoints_iff_originalRanges (seven : Claim.cubicSevenfolds)
    (single : Claim.fiveOutputsOneLine) (six : Claim.geometricSingularPlane) :
    Claim.lineAndIsolatedPoints ↔ linePointsFourMiddle ∧ linePointsFiveMiddle := by
  apply Iff.trans _ (maximalLinearLinePoints_iff_originalRanges seven single)
  constructor
  · intro all K _ _ n
    apply (all K n).monoFamily
    rintro F _ _ ⟨cod,f,Q,form,_,_,base⟩
    exact ⟨cod,f,Q,form,base⟩
  intro few K _ _ n
  have small := basesThroughFive_of_strongCutoff strongCoefficientCutoff_proved K n
  apply ((small.union (few K n)).union (((six K n).withEpsilon).union (sevenOutputLine_count K n))).monoFamily
  rintro F _ _ ⟨cod,f,Q,model,base⟩
  by_cases low : f≤3
  · have eff := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod Q model
    exact Or.inl (Or.inl (by omega))
  by_cases mid : f≤5
  · exact Or.inl (Or.inr ⟨cod,f,Q,model,by omega,mid,base⟩)
  by_cases sixEq : f=6
  · subst f
    exact Or.inr (Or.inl ⟨Q,model,trivial⟩)
  obtain ⟨U,two,van⟩ : ∃ U : Submodule (Alg K) (Vec (Alg K) 4),finrank (Alg K) U=2 ∧ linearPoints U⊆Q.base := by
    rcases base with ⟨U,two,van,_,_⟩|⟨⟨U,two,eq⟩,_⟩
    · exact ⟨U,two,van⟩
    · exact ⟨U,two,eq.ge⟩
  obtain ⟨eq,line⟩ := highOutputLine Q (by omega) U two van
  subst f
  exact Or.inr (Or.inr ⟨Q,model,line⟩)

end DimensionGrowth
