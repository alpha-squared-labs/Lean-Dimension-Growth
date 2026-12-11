/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilFullHessian
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilRootCount
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.FullHessianWidthCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveWidthCount
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The six-variable regular pencil and eight-variable regular quotient over a fixed number field
in their original coordinates. The only required count has ten coordinates, two vertex directions,
and coefficient height in a strict intermediate interval. -/
public noncomputable section
namespace DimensionGrowth

/-- The multiple defining a short vertex is fixed before the equation,
the height and the exponent loss. -/
@[expose] def regularPencilTenCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ M≥(1:ℝ), withEpsilon K 10 (fun F B ↦
    pencilCase F 6 Pencil.regular ∧ B^(4/7:ℝ)<coeffHeight F ∧
      coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B))

/-- At eleven coordinates the Hessian lower-height range ends at B^(6/7),
which overlaps the strong original coefficient cutoff at B^(19/25). -/
theorem regularPencil_elevenShortFree (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ), withEpsilon K 11 (fun F B ↦ pencilCase F 6 Pencil.regular ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,small⟩ := eightEffective_fullHessian_shortFree_atHeight K 11 (by decide) (by decide)
  refine ⟨M,one,?_⟩
  intro ε ep
  obtain ⟨C,cp,count⟩ := ((strongCoefficientCutoff_proved K 11).union small) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨pencil,free⟩
  apply count F geo B two
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by decide,big⟩
  exact Or.inr ⟨pencil.choose_spec.1,regularPencil_originalHessian geo.1 pencil,
    (le_of_not_ge big).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)),free⟩

private theorem regularPencil_tenShortFree (ten : regularPencilTenCount) (K : Type) [Field K] [NumberField K] :
    ∃ M≥(1:ℝ), withEpsilon K 10 (fun F B ↦ pencilCase F 6 Pencil.regular ∧ shortFree F (M*B)) := by
  obtain ⟨D,one,small⟩ := eightEffective_fullHessian_shortFree_atHeight K 10 (by decide) (by decide)
  obtain ⟨M,_,middle⟩ := ten K
  refine ⟨max D M,one.trans (le_max_left ..),?_⟩
  intro ε ep
  obtain ⟨C,cp,count⟩ := (((strongCoefficientCutoff_proved K 10).union small).union middle) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨pencil,free⟩
  apply count F geo B two
  have shrink {c : ℝ} (h : c≤max D M) : shortFree F (c*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
  by_cases big : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl (Or.inl ⟨by decide,big⟩)
  by_cases low : coeffHeight F≤B^(4/7:ℝ)
  · exact Or.inl (Or.inr ⟨pencil.choose_spec.1,regularPencil_originalHessian geo.1 pencil,
      by convert low using 2; norm_num,shrink (le_max_left ..)⟩)
  exact Or.inr ⟨pencil,lt_of_not_ge low,lt_of_not_ge big,shrink (le_max_right ..)⟩

/-- The all-height `Claim.sixVariableRegularPencil` estimate in every vertex dimension is equivalent to
one ten-coordinate estimate. All the induction bases and the large ambient
estimates use the original number-field height. -/
theorem sixVariableRegularPencil_iff_ten (seven : Claim.cubicSevenfolds) :
    Claim.sixVariableRegularPencil ↔ regularPencilTenCount := by
  constructor
  · intro all K _ _
    exact ⟨1,le_rfl,(all K 10).monoFamily fun _ _ _ h ↦ h.1⟩
  intro ten K _ _ n
  by_cases below : n<8
  · intro ε _
    refine ⟨1,one_pos,?_⟩
    rintro F _ _ _ ⟨_,eff,_⟩
    have := effective_le_variables F
    omega
  by_cases eight : n=8
  · subst n
    have six : withEpsilon K 8 (fun _ _ ↦ True) := fun ε h ↦ cubicEstimate_of_variety (cubicSixfolds_proved K 7 ε h)
    exact six.monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨j,rfl⟩ : ∃ j,n=8+j := ⟨n-8,by omega⟩
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε h ↦ cubicEstimate_of_variety (seven K 8 ε h)
  have lift := fixedFamilyInduction K 8 1 (fun G ↦ pencilCase G 6 Pencil.regular) (by decide)
    (base.monoFamily fun _ _ _ _ ↦ trivial)
  apply (lift ?_ j (by omega)).monoFamily
  · intro F _ _ pencil
    exact (pencilCase_effectivePresentation 6 Pencil.regular F).mp pencil
  intro a ha
  let N := 8+a+1
  have lo : 10≤N := by dsimp [N]; omega
  have free : ∃ M≥(1:ℝ), withEpsilon K N (fun F B ↦ pencilCase F 6 Pencil.regular ∧ shortFree F (M*B)) := by
    by_cases many : 12≤N
    · obtain ⟨M,one,small⟩ := eightEffective_largeAmbient_shortFree boxesAndGrid_proved K N many
      refine ⟨M,one,((strongCoefficientCutoff_proved K N).union small).monoFamily ?_⟩
      rintro F B _ ⟨pencil,free⟩
      by_cases big : B^(19/25:ℝ)≤coeffHeight F
      · exact Or.inl ⟨by omega,big⟩
      exact Or.inr ⟨pencil.choose_spec.1,le_of_not_ge big,free⟩
    rcases (show N=10 ∨ N=11 by omega) with size|size
    · exact size ▸ regularPencil_tenShortFree ten K
    · exact size ▸ regularPencil_elevenShortFree K
  obtain ⟨M,one,count⟩ := free
  refine ⟨M,zero_lt_one.trans_le one,count.monoFamily ?_⟩
  exact fun F _ _ h ↦ ⟨(pencilCase_effectivePresentation 6 Pencil.regular F).mpr h.1,h.2⟩

/-- The eight-variable regular quotient and six-variable regular pencil estimates have the same
remaining arithmetic input. When the regular member has trivial kernel it is regular modulo the
common radical. The positive-dimensional common radicals are handled by the original flag counts. -/
theorem eightVariableRegularQuotient_iff_sixPencil (seven : Claim.cubicSevenfolds) :
    Claim.eightVariableRegularQuotient ↔ Claim.sixVariableRegularPencil := by
  constructor
  · intro count K _ _ n
    apply (count K n).monoFamily
    rintro F _ _ ⟨P,eff,model,minimum,t,det⟩
    have nonzero : t≠0 := fun z ↦ det (by simp [z,Pencil.matrix])
    refine ⟨P,eff,model,minimum,t,nonzero,fun x ↦ ⟨fun hx u ↦ ?_,fun all ↦ all t⟩⟩
    have zero := Matrix.mulVec_injective_of_det_ne_zero det (hx.trans (Matrix.mulVec_zero _).symm)
    rw [zero,Matrix.mulVec_zero]
  · have low : Claim.lowDimensionalCubics := fun K _ _ N ε h ↦
      ((cubicDimensionGrowthThroughSix K N h).union (seven K N ε h)).monoFamily (fun _ hd ↦ by omega)
    exact fun six ↦ eightRegularQuotient_of_sixPencil six low strongCoefficientCutoff_proved fixedFamilyInduction
      divisibilityOnFlag resultantCount boxesAndGrid_proved

/-- In every original dimension the eight-variable regular quotient reduces to the six-variable
regular pencil count at ten original coordinates in the same strict interval of coefficient
heights. -/
theorem eightVariableRegularQuotient_iff_ten (seven : Claim.cubicSevenfolds) :
    Claim.eightVariableRegularQuotient ↔ regularPencilTenCount :=
  (eightVariableRegularQuotient_iff_sixPencil seven).trans (sixVariableRegularPencil_iff_ten seven)

end DimensionGrowth
