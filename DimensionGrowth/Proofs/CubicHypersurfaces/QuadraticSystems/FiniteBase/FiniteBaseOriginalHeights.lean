/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOriginalDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.FiniteNormalSectionHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSingularPlanes
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineMiddle
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourMiddle
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteTwelveCount
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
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

/-! Finite-base quaternary systems on the original projective height ball.
The generic four- and five-output estimates reduce to three strict coefficient
windows. The six-output portion uses the sharp descent obstruction from `Claim.finiteFourNormalBase`. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

abbrev finiteBaseGeneric {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f) : Prop :=
  M.base.Finite ∧ M.genericallyFinite

theorem finiteBaseGeneric_originalRanks {K : Type} [Field K] [CharZero K] {n f : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (many : 4≤f) (shape : geomNormal F 4 f finiteBaseGeneric) :
    effective F=f+4 ∧ ∃ x,eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank := by
  obtain ⟨M,model,_,gen⟩ := shape
  exact ⟨genericallyFiniteNormal_effective hom M model gen,M.genericallyFinite_sectionHessian
    (hom.map _) model gen ⟨0,by omega⟩⟩

theorem finiteBaseGeneric_singularCodim {K : Type} [Field K] [CharZero K] {n f : ℕ} {F : Poly K n}
    (many : 4≤f) (shape : geomNormal F 4 f finiteBaseGeneric) : singularCodim F 3 := by
  obtain ⟨M,⟨L,sur,val⟩,finite,gen⟩ := shape
  have size : f+4≤n := by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective sur
  exact ⟨n-4,(M.finiteBase_singularPlanes ⟨L,sur,val⟩ gen finite (by omega)).1,by omega⟩

theorem finiteBase_fiveTwelve_middle (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 12 (fun F ↦ geomNormal F 4 5 finiteBaseGeneric) 4 :=
  fiveSingleLineFinite_twelve_of_hessianWitness K _
    (fun geo h ↦ (finiteBaseGeneric_originalRanks geo.1 (by decide) h).1)
    (fun geo h ↦ (finiteBaseGeneric_originalRanks geo.1 (by decide) h).2)

@[expose] def finiteBaseFourMiddle : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ geomNormal F 4 4 finiteBaseGeneric ∧
    B^(2/3:ℝ)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B))

@[expose] def finiteBaseFiveMiddle : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  10≤n → n≤11 → fiveSingleLineMiddleCount K n (fun F ↦ geomNormal F 4 5 finiteBaseGeneric) 4

private theorem finiteBase_fourFree (middle : finiteBaseFourMiddle)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (lo : 10≤n) :
    ∃ R≥(1:ℝ),withEpsilon K n (fun F B ↦
      (singularCodim F 3 ∧ geomNormal F 4 4 finiteBaseGeneric) ∧ shortFree F (R*B)) := by
  by_cases ten : n=10
  · subst n
    obtain ⟨D,d,low⟩ := eightFullHessian_ten_twoThirds K
    obtain ⟨M,_,mid⟩ := middle K
    refine ⟨max D M,d.trans (le_max_left ..),?_⟩
    intro ε ep
    obtain ⟨C,pos,count⟩ := (((strongCoefficientCutoff_proved K 10).union low).union mid) ε ep
    refine ⟨C,pos,?_⟩
    rintro F geo B two ⟨⟨cod,shape⟩,free⟩
    have shrink {c : ℝ} (h : c≤max D M) : shortFree F (c*B) := fun x hx ↦ free x
      ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
    apply count F geo B two
    by_cases big : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl (Or.inl ⟨by decide,big⟩)
    by_cases cheap : coeffHeight F≤B^(2/3:ℝ)
    · obtain ⟨eff,x,_,rk⟩ := finiteBaseGeneric_originalRanks geo.1 (by decide) shape
      exact Or.inl (Or.inr ⟨eff,⟨x,rk⟩,cheap,shrink (le_max_left ..)⟩)
    exact Or.inr ⟨shape,lt_of_not_ge cheap,lt_of_not_ge big,shrink (le_max_right ..)⟩
  by_cases eleven : n=11
  · subst n
    obtain ⟨M,one,count⟩ := fullHessian_elevenShortFree K
    refine ⟨M,one,count.monoFamily ?_⟩
    rintro F _ geo ⟨⟨_,shape⟩,free⟩
    obtain ⟨eff,x,_,rk⟩ := finiteBaseGeneric_originalRanks geo.1 (by decide) shape
    exact ⟨eff,⟨x,rk⟩,free⟩
  obtain ⟨D,d,low⟩ := eightEffective_largeAmbient_shortFree boxesAndGrid_proved K n (by omega)
  refine ⟨D,d,((strongCoefficientCutoff_proved K n).union low).monoFamily ?_⟩
  rintro F B geo ⟨⟨_,shape⟩,free⟩
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,big⟩
  exact Or.inr ⟨(finiteBaseGeneric_originalRanks geo.1 (by decide) shape).1,le_of_not_ge big,free⟩

private theorem finiteBase_fiveFree (middle : finiteBaseFiveMiddle)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (lo : 10≤n) :
    ∃ R≥(1:ℝ),withEpsilon K n (fun F B ↦
      (singularCodim F 3 ∧ geomNormal F 4 5 finiteBaseGeneric) ∧ shortFree F (R*B)) := by
  by_cases hi : n≤12
  · have remaining : fiveSingleLineMiddleCount K n (fun F ↦ geomNormal F 4 5 finiteBaseGeneric) 4 := by
      by_cases tw : n=12
      · exact tw ▸ finiteBase_fiveTwelve_middle K
      exact middle K n lo (by omega)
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
    · obtain ⟨eff,x,_,rk⟩ := finiteBaseGeneric_originalRanks geo.1 (by decide) shape
      exact Or.inl (Or.inr ⟨eff,⟨x,rk⟩,cheap,shrink (le_max_left ..)⟩)
    exact Or.inr ⟨cod,shape,lt_of_not_ge cheap,lt_of_not_ge big,shrink (le_max_right ..)⟩
  obtain ⟨D,d,low⟩ := nineVariable_largeAmbient_shortFree boxesAndGrid_proved K n (by omega)
  refine ⟨D,d,((strongCoefficientCutoff_proved K n).union low).monoFamily ?_⟩
  rintro F B geo ⟨⟨_,shape⟩,free⟩
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,big⟩
  exact Or.inr ⟨(finiteBaseGeneric_originalRanks geo.1 (by decide) shape).1,le_of_not_ge big,free⟩

private theorem finiteBase_genericAllHeights (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (f : ℕ) (lo : 4≤f) (hi : f≤5)
    (short : ∀ n,10≤n → ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (singularCodim F 3 ∧ geomNormal F 4 f finiteBaseGeneric) ∧ shortFree F (M*B))) (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 f finiteBaseGeneric) := by
  let P (G : Poly K (f+4)) := (effective G=f+4 ∧ geomNormal G 4 f finiteBaseGeneric) ∧ singularCodim G 3
  let family (s : ℕ) (F : Poly K s) := ∃ G : Poly K (f+4),P G ∧ presents F (fun x ↦ eval x G)
  have eq {s} (F : Poly K s) (geo : geoForm 3 F) :
      (singularCodim F 3 ∧ geomNormal F 4 f finiteBaseGeneric) ↔ family s F := by
    constructor
    · rintro ⟨cod,shape⟩
      obtain ⟨G,hG,L,onto,values⟩ := (geomNormal_effectivePresentation finiteBaseGeneric F).mp
        ⟨(finiteBaseGeneric_originalRanks geo.1 lo shape).1,shape⟩
      exact ⟨G,⟨hG,((surjectiveQuotient_singularGeometry L onto geo values).1 3).mp cod⟩,L,onto,values⟩
    rintro ⟨G,⟨full,cod⟩,L,onto,values⟩
    exact ⟨((surjectiveQuotient_singularGeometry L onto geo values).1 3).mpr cod,
      ((geomNormal_effectivePresentation finiteBaseGeneric F).mpr ⟨G,full,L,onto,values⟩).2⟩
  by_cases low : n<8
  · intro ε _
    refine ⟨1,one_pos,?_⟩
    rintro F geo B two ⟨_,shape⟩
    have rk := (finiteBaseGeneric_originalRanks geo.1 lo shape).1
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

/-- The generic part of `Claim.finiteFourNormalBase` at four and five outputs is equivalent to
three windows over the fixed number field. No codimension or rational plane
hypothesis is imposed on the projective count. -/
theorem finiteBase_genericFourFive_iff_middle (seven : Claim.cubicSevenfolds) :
    (∀ (K : Type) [Field K] [NumberField K] (n : ℕ),withEpsilon K n
      (fun F _ ↦ withNormal F 4 (fun f M ↦ 4≤f ∧ f≤5 ∧ finiteBaseGeneric M))) ↔
    finiteBaseFourMiddle ∧ finiteBaseFiveMiddle := by
  constructor
  · intro all
    constructor
    · intro K _ _
      refine ⟨1,le_rfl,(all K 10).monoFamily ?_⟩
      rintro F B _ ⟨⟨M,model,base⟩,_⟩
      exact ⟨4,M,model,by decide,by decide,base⟩
    · intro K _ _ n _ _
      refine ⟨1,le_rfl,(all K n).monoFamily ?_⟩
      rintro F B _ ⟨_,⟨M,model,base⟩,_⟩
      exact ⟨5,M,model,by decide,by decide,base⟩
  rintro ⟨four,five⟩ K _ _ n
  have c4 := finiteBase_genericAllHeights seven K 4 (by decide) (by decide) (finiteBase_fourFree four K) n
  have c5 := finiteBase_genericAllHeights seven K 5 (by decide) (by decide) (finiteBase_fiveFree five K) n
  apply (c4.union c5).monoFamily
  rintro F _ _ ⟨f,M,model,lo,hi,base⟩
  rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
  · exact Or.inl ⟨finiteBaseGeneric_singularCodim (by decide : 4≤4) ⟨M,model,base⟩,M,model,base⟩
  exact Or.inr ⟨finiteBaseGeneric_singularCodim (by decide : 4≤5) ⟨M,model,base⟩,M,model,base⟩

end DimensionGrowth
