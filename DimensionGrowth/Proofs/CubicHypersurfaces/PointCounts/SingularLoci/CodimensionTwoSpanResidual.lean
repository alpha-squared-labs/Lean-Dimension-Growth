/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanCount
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightHeightRange
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.FullHessianWidthCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSpanQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.SmallCubicCones
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! Counting the moving six-variable tangent pencils of `Claim.codimensionTwoSpan` and reducing
its eight-effective-variable case to short-free original boxes in ten or
eleven coordinates. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Every rank-four moving block in six tangent coordinates gives `Claim.movingEightModel`,
including cubics with an arbitrary vertex over the original field. -/
theorem fourMovingPencil_count (moving : Claim.movingEightModel)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ pencilCase F 6 (fun P ↦ P.movingBlock 4 1 1 2)) := by
  apply (moving K n).monoFamily
  rintro F _ _ ⟨P,rank,model,minimum,block⟩
  exact ⟨rank,P.fourMovingBlock_movingEight ((effective_baseChange F).trans rank) model minimum block⟩

/-- All three nonregular moving blocks without a common isotropic four-space
are counted. The rank-five bounds apply in the original quotient frame. -/
theorem sixMovingPencil_count (seven : Claim.cubicSevenfolds) (moving : Claim.movingEightModel)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧
      pencilCase F 6 (fun P ↦ ¬P.regularModRadical ∧ ¬P.hasIsotropicFour)) := by
  have rect := eightWeightAlternatives_of_tenBinary boxesAndGrid_proved latticeMinima resultantCount
    rectangularCone_of_commonWidths cubicSixfolds_proved
    (eightWeight_tenBinaryCount boxesAndGrid_proved latticeMinima resultantCount)
  have five := fiveMovingPencil_count cubicSixfolds_proved seven strongCoefficientCutoff_proved
    fixedFamilyInduction quotientMonomials rect K n
  apply ((fourMovingPencil_count moving K n).union five).monoFamily
  rintro F _ _ ⟨cod,P,rank,model,minimum,nonreg,nofour⟩
  rcases P.six_movingBlock_cases minimum nonreg nofour with block | five
  · exact Or.inl ⟨P,rank,model,minimum,block⟩
  · exact Or.inr ⟨cod,P,rank,model,minimum,five⟩

/-- The original-coordinate height, vertex and geometric restrictions
left after the moving-pencil counts. -/
@[expose] def eightSpanResidualFamily {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M : ℝ) : Family K n := fun F B ↦
    effective F=8 ∧ singularCodim F 3 ∧ spanCase F 2 ∧
      B^(((n-8:ℕ):ℝ)/5)<coeffHeight F ∧ coeffHeight F<B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ¬movingEight (geometric F) ∧ ¬pencilCase F 6 (fun P ↦ ¬P.regularModRadical ∧ ¬P.hasIsotropicFour) ∧
      ((∃ x, 8≤(hessian (geometric F) x).rank) → n=10 ∧ B^(4/7:ℝ)<coeffHeight F) ∧
      (pencilCase F 6 Pencil.regularModRadical ∨ spanCase F 4)

/-- The remaining eight-effective-variable count in two original ambient
dimensions. A Hessian of rank eight leaves only ten coordinates and the
shorter interval starting above the four-sevenths power of the height. -/
@[expose] def eightSpanResidualCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → n ≤ 11 →
    ∃ M ≥ (1:ℝ), withEpsilon K n (eightSpanResidualFamily M)

private theorem span_effectivePresentation {K : Type} [Field K] [CharZero K] {n : ℕ} (F : Poly K n)
    (geo : geoForm 3 F) : (effective F=8 ∧ singularCodim F 3 ∧ spanCase F 2) ↔
      ∃ G : Poly K 8, (effective G=8 ∧ singularCodim G 3 ∧ spanCase G 2) ∧ presents F (fun x ↦ eval x G) := by
  have transfer {G : Poly K 8} (L : Vec K n →ₗ[K] Vec K 8) (onto : Function.Surjective L)
      (values : ∀ x, eval x F=eval (L x) G) :
      (effective F=8 ∧ singularCodim F 3 ∧ spanCase F 2) ↔
        (effective G=8 ∧ singularCodim G 3 ∧ spanCase G 2) := by
    rw [surjectiveQuotient_effective L onto values,((surjectiveQuotient_singularGeometry L onto geo values).1 3),
      surjectiveQuotient_spanCase L onto values 2]
  constructor
  · intro h
    obtain ⟨G,L,onto,values⟩ := effective_presentation F h.1
    exact ⟨G,(transfer L onto values).mp h,L,onto,values⟩
  · rintro ⟨G,h,L,onto,values⟩
    exact (transfer L onto values).mpr h

/-- Necessary and sufficient finite-dimensional remainder for all of `Claim.codimensionTwoSpan` at
effective rank eight. The two height endpoints and every original dimension
with at least four vertex variables are already counted. -/
theorem eightCodimensionTwoSpan_iff_residual (seven : Claim.cubicSevenfolds) (moving : Claim.movingEightModel) :
    (∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (fun F _ ↦ effective F=8 ∧ singularCodim F 3 ∧ spanCase F 2)) ↔
    eightSpanResidualCount := by
  constructor
  · intro all K _ _ n _ _
    exact ⟨1,le_rfl,(all K n).monoFamily fun _ _ _ h ↦ ⟨h.1,h.2.1,h.2.2.1⟩⟩
  intro residual K _ _ n
  by_cases below : n<8
  · intro ε _
    refine ⟨1,one_pos,?_⟩
    rintro F _ _ _ ⟨rank,_⟩
    have := effective_le_variables F
    omega
  by_cases eight : n=8
  · subst n
    have base : withEpsilon K 8 (fun _ _ ↦ True) := fun ε h ↦ cubicEstimate_of_variety (cubicSixfolds_proved K 7 ε h)
    exact base.monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨a,rfl⟩ : ∃ a,n=8+a := ⟨n-8,by omega⟩
  let family (G : Poly K 8) := effective G=8 ∧ singularCodim G 3 ∧ spanCase G 2
  have base : withEpsilon K 9 (fun _ _ ↦ True) := fun ε h ↦ cubicEstimate_of_variety (seven K 8 ε h)
  have lift := fixedFamilyInduction K 8 1 family (by decide) (base.monoFamily fun _ _ _ _ ↦ trivial)
  apply (lift ?_ a (by omega)).monoFamily
  · intro F _ geo h
    exact (span_effectivePresentation F geo).mp h
  intro j hj
  let N := 8+j+1
  have lo : 10≤N := by dsimp [N]; omega
  by_cases hi : N≤11
  · obtain ⟨D,one,small⟩ := eightEffective_shortFree_lowerRange K N lo hi
    obtain ⟨H,_,hessianCount⟩ := eightEffective_fullHessian_shortFree_atHeight K N lo hi
    obtain ⟨M,_,remaining⟩ := residual K N lo hi
    have cases := (moving K N).union ((sixMovingPencil_count seven moving K N).union remaining)
    let radius := max D (max H M)
    have radD : D≤radius := le_max_left ..
    have radH : H≤radius := (le_max_left ..).trans (le_max_right ..)
    have radM : M≤radius := (le_max_right ..).trans (le_max_right ..)
    refine ⟨radius,zero_lt_one.trans_le (one.trans radD),?_⟩
    intro ε ep
    obtain ⟨C,cp,count⟩ := (((strongCoefficientCutoff_proved K N).union small).union (hessianCount.union cases)) ε ep
    refine ⟨C,cp,?_⟩
    rintro F geo B two ⟨present,free⟩
    obtain ⟨eff,cod,span⟩ := (span_effectivePresentation F geo).mpr present
    apply count F geo B two
    have shrink {c : ℝ} (h : c≤radius) : shortFree F (c*B) := fun x hx ↦ free x
      ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right h (by linarith))⟩
    by_cases high : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl (Or.inl ⟨by omega,high⟩)
    by_cases low : coeffHeight F≤B^(((N-8:ℕ):ℝ)/5)
    · exact Or.inl (Or.inr ⟨eff,low,shrink radD⟩)
    apply Or.inr
    by_cases hessianLow : (∃ x, 8≤(hessian (geometric F) x).rank) ∧ coeffHeight F≤B^(((N-8:ℕ):ℝ)/(7/2))
    · exact Or.inl ⟨eff,hessianLow.1,hessianLow.2,shrink radH⟩
    apply Or.inr
    by_cases explicit : movingEight (geometric F)
    · exact Or.inl ⟨eff,explicit⟩
    apply Or.inr
    by_cases block : pencilCase F 6 (fun P ↦ ¬P.regularModRadical ∧ ¬P.hasIsotropicFour)
    · exact Or.inl ⟨cod,block⟩
    have hessianRange (full : ∃ x, 8≤(hessian (geometric F) x).rank) : N=10 ∧ B^(4/7:ℝ)<coeffHeight F := by
      have price := lt_of_not_ge (fun h ↦ hessianLow ⟨full,h⟩)
      rcases (show N=10 ∨ N=11 by omega) with ten | eleven
      · exact ⟨ten,by norm_num [ten] at price; exact price⟩
      · have power : B^(19/25:ℝ) ≤ B^(((N-8:ℕ):ℝ)/(7/2)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [eleven])
        exact (high (power.trans price.le)).elim
    refine Or.inr ⟨eff,cod,span,lt_of_not_ge low,lt_of_not_ge high,shrink radM,explicit,block,hessianRange,?_⟩
    obtain ⟨m,P,width,model,minimum,_⟩ := codimensionTwoSpan_pencilCase quadraticIdealOfSpan_bound geo cod span
    have same : m=6 := by omega
    subst m
    by_cases reg : P.regularModRadical
    · exact Or.inl ⟨P,width,model,minimum,reg⟩
    by_cases four : P.hasIsotropicFour
    · obtain ⟨W,size,iso⟩ := four
      exact Or.inr (P.six_isotropicFour_spanCase geo.1 cod model W size iso)
    exact (block ⟨P,width,model,minimum,reg,four⟩).elim
  obtain ⟨M,one,estimate⟩ := eightEffective_largeAmbient_shortFree boxesAndGrid_proved K N (by omega)
  refine ⟨M,zero_lt_one.trans_le one,((strongCoefficientCutoff_proved K N).union estimate).monoFamily ?_⟩
  rintro F B geo ⟨present,free⟩
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  exact Or.inr ⟨((span_effectivePresentation F geo).mpr present).1,le_of_not_ge high,free⟩

/-- All of `Claim.codimensionTwoSpan` is equivalent to its original large-effective-rank estimate
and the indicated short-free remainder in ten and eleven coordinates. -/
theorem codimensionTwoSpan_iff_large_and_eightResidual (seven : Claim.cubicSevenfolds)
    (moving : Claim.movingEightModel) :
    Claim.codimensionTwoSpan ↔ Claim.largeCodimensionTwoSpan ∧ eightSpanResidualCount := by
  have eight := eightCodimensionTwoSpan_iff_residual seven moving
  constructor
  · intro all
    exact ⟨fun K _ _ n ↦ (all K n).monoFamily fun _ _ _ h ↦ h.2,
      eight.mp (fun K _ _ n ↦ (all K n).monoFamily fun _ _ _ h ↦ h.2)⟩
  rintro ⟨large,residual⟩ K _ _ n
  have small := basesThroughFive_of_strongCutoff strongCoefficientCutoff_proved
  apply ((small K n).union (((eight.mpr residual) K n).union (large K n))).monoFamily
  rintro F _ _ ⟨cod,span⟩
  rcases lt_trichotomy (effective F) 8 with low | eq | high
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨eq,cod,span⟩)
  · exact Or.inr (Or.inr ⟨high,cod,span⟩)

end DimensionGrowth
