/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearConicHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineRadicalReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineRadicalAllHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonoppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentre

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearEpsilonParents
public import DimensionGrowth.Sharp.ShortRange
public import DimensionGrowth.Sharp.CubicFiniteBase
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourComplete
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFiveEffectiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShortFreeCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternarySurfaceFibreConic
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineCubicModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearNormalQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceReduction
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MaximalLinearEpsilonParents. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier


def Claim.cubicLinearCases : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
    shortRange K n (fun F ↦ 8 ≤ effective F ∧ effective F ≤ 9 ∧ singularCodim F 3 ∧ spanCase F 4 ∧
      ¬ singleLineSmallFibreModel 4 F ∧ ¬ fiveSingleLineRadicalModel (geometric F))

namespace SharpLine

private theorem contracted (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) :
    shortRange K n (fun F ↦ singularCodim F 3 ∧ geomNormal F 4 4 linePointSystem ∧
      ¬ singleLineSmallFibreModel 4 F) := by
  have small : shortRange K n (fun F ↦ singularCodim F 3 ∧ geomNormal F 4 4
      (fun M ↦ lineAndPoints M.base ∧ ∀ y≠0,affineDim (M.fiber y)≤1)) :=
    LinePoint.fourSmallShortFree Result.goodReduction Result.displacementBudget.2 Result.twoPrimeDifference
      Result.quadraticAndScalarSums referenceEtaleSeed geometricCoefficientEmbedding Result.nonsplitOrthogonality
      Result.fourierSupport Result.fourNormalRows Result.fourNormalSingle K n hn
  have large := LinePoint.contractedSharp Result.goodReduction referenceEtaleSeed geometricCoefficientEmbedding
    Result.nonsplitOrthogonality Result.fourierSupport Result.displacementBudget.2 K n
  apply (small.join (shortRange.lift large)).restrict
  rintro F _ ⟨cod,⟨M,present,shape⟩,no⟩
  by_cases wide : ∃ y,y≠0 ∧ 1<affineDim (M.fiber y)
  · right
    obtain ⟨y,ny,big⟩ := wide
    have gen := linePointSystem_genericallyFinite M (by decide) shape
    have dim : 2≤affineDim (M.fiber y) :=
      le_of_not_gt (fun h ↦ big.not_ge (ENat.WithBot.lt_add_one_iff.mp h))
    refine ⟨cod,M,present,gen,?_⟩
    rcases shape with ⟨U,two,line,fin,_⟩|⟨⟨U,two,line⟩,_⟩
    · exact ⟨U,two,line,fin,y,ny,dim⟩
    · exact ⟨U,two,line ▸ Set.Subset.rfl,line ▸ (by simp),y,ny,dim⟩
  have levels (y) (ny : y≠0) : affineDim (M.fiber y)≤1 := le_of_not_gt (fun h ↦ wide ⟨y,ny,h⟩)
  rcases shape with ext|⟨line,gen⟩
  · exact Or.inl ⟨cod,M,present,ext,levels⟩
  exact (no ⟨M,present,line,gen,levels⟩).elim

end SharpLine

theorem Result.cubicLinearCases : Claim.cubicLinearCases := by
  intro K _ _ n hn
  have conic := PlaneConicFour.conicSharp goodReduction referenceEtaleSeed geometricCoefficientEmbedding
    nonsplitOrthogonality fourierSupport displacementBudget.2 planeInBase K n
  have marked := (shortRange.lift conic).join (shortRange.lift (skewLinesOrConic K n))
  have points : shortRange K n (fun F ↦ singularCodim F 3 ∧ geomNormal F 4 5 (fun M ↦ lineAndPoints M.base)) :=
    LinePoint.fiveShortFree goodReduction displacementBudget.2 twoPrimeDifference quadraticAndScalarSums
      referenceEtaleSeed geometricCoefficientEmbedding nonsplitOrthogonality fourierSupport
      fourNormalRows fourNormalSingle K n hn
  have small : shortRange K n (fun F ↦ singleLineSmallFibreModel 5 F) :=
    singleLine_shortFree_of_nonopposite 5 (by decide)
      (SingleLineFive.effectiveRows referenceEtaleSeed geometricCoefficientEmbedding nonsplitOrthogonality fourierSupport)
      K n hn (by omega)
  have four := (SharpLine.contracted K n hn).join (shortRange.lift (singleLineSurfaceImage K n).2)
  apply (((cubicFiniteBase K n hn).join marked).join (four.join (points.join small))).restrict
  rintro F geo ⟨eff,cap,cod,span,no,nonrad⟩
  obtain ⟨f,M,model,rank⟩ := maximalLinear_normalModel geo cod span
  have lo : 4 ≤ f := by omega
  have hi : f ≤ 5 := by omega
  rcases quaternaryBase_classification M lo with finite|plane|line|ext|⟨rfl,skew⟩|conic
  · exact Or.inl (Or.inl ⟨eff,f,lo,hi,M,model,finite⟩)
  · obtain ⟨L,A,inj,sym,rk,res⟩ := quaternaryPlaneBase_conic M plane
    have mark : M.vanishesOnPlaneConic 2 := ⟨L,A,inj,sym,by omega,res⟩
    rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
    · exact Or.inl (Or.inr (Or.inl ⟨cod,M,model,mark⟩))
    exact Or.inl (Or.inr (Or.inr (Or.inr ⟨M,model,Or.inl mark⟩)))
  · rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
    · by_cases gen : M.genericallyFinite
      · exact Or.inr (Or.inl (Or.inl ⟨cod,⟨M,model,Or.inr ⟨line,gen⟩⟩,no⟩))
      exact Or.inr (Or.inl (Or.inr ⟨cod,M,model,line,fourOutput_smallImage_surface M gen⟩))
    by_cases wide : ∃ y≠0,2≤affineDim (M.fiber y)
    · obtain ⟨y,ny,dim⟩ := wide
      exact Or.inl (Or.inr (Or.inr (Or.inr ⟨M,model,Or.inr
        ⟨cod,quaternarySurfaceFibre_vanishesOnPlaneConic M y ny dim⟩⟩)))
    by_cases gen : M.genericallyFinite
    · have levels (y) (ny : y≠0) : affineDim (M.fiber y)≤1 :=
        ENat.WithBot.lt_add_one_iff.mp (lt_of_not_ge (fun h ↦ wide ⟨y,ny,h⟩))
      exact Or.inr (Or.inr (Or.inr ⟨M,model,line,gen,levels⟩))
    exact (nonrad (fiveSingleLine_radicalModel cod M model line gen)).elim
  · rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
    · exact Or.inr (Or.inl (Or.inl ⟨cod,⟨M,model,Or.inl ext⟩,no⟩))
    exact Or.inr (Or.inr (Or.inl ⟨cod,M,model,ext⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨M,model,skew⟩)))
  rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
  · exact Or.inl (Or.inr (Or.inl ⟨cod,M,model,conic⟩))
  exact Or.inl (Or.inr (Or.inr (Or.inr ⟨M,model,Or.inl conic⟩)))

end DimensionGrowth
