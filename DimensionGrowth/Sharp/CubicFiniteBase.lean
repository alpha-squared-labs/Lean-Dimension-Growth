/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryCentreBinarySquare
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageFourRemaining
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseFourOutputComplete
public import DimensionGrowth.Sharp.ShortRange
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseThinEndpointCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadraticConeActiveCount
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricProjective
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FiniteBaseFourOutputComplete. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier


def Claim.cubicFiniteBase : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
    shortRange K n (fun F ↦ 8 ≤ effective F ∧
      ∃ f, 4 ≤ f ∧ f ≤ 5 ∧ geomNormal F 4 f (fun M ↦ M.base.Finite))

open FiniteBaseQuadricRuling in
theorem Result.cubicFiniteBase : Claim.cubicFiniteBase := by
  intro K _ _ n hn
  have generic (f : ℕ) (lo : 4 ≤ f) (hi : f ≤ 5) :
      shortRange K n (fun F ↦ geomNormal F 4 f finiteBaseGeneric) :=
    quaternaryFinite_geometricShortFree goodReduction displacementBudget.2 twoPrimeDifference quadraticAndScalarSums
      referenceEtaleSeed geometricCoefficientEmbedding nonsplitOrthogonality fourierSupport K f n lo (by omega) hn (by omega)
  have thin (f : ℕ) (lo : 4 ≤ f) (hi : f ≤ 5) :
      shortRange K n (fun F ↦ geomNormal F 4 f (fun M ↦ M.activeThinEndpoints)) :=
    finiteBaseSmallImage_shortFree_of_system displacementBudget.2 twoPrimeDifference f (fun _ _ M ↦ M.activeThinEndpoints)
      (finiteBaseThinEndpoints_correlation quadraticAndScalarSums referenceEtaleSeed geometricCoefficientEmbedding
         nonsplitOrthogonality fourierSupport f lo hi)
      (fun _ _ _ M _ h model hom ↦ M.activeNormalRadical_effective h.2.2 model hom)
      goodReduction (activeThinEndpoints_systemTests f) K n hn (by omega)
  have cone : shortRange K n (fun F ↦ geomNormal F 4 4 activeCone) :=
    finiteBaseSmallImage_shortFree_of_system displacementBudget.2 twoPrimeDifference 4 (fun _ _ ↦ activeCone)
      (activeCone_correlation quadraticAndScalarSums referenceEtaleSeed geometricCoefficientEmbedding
        nonsplitOrthogonality fourierSupport)
      (fun _ _ _ M _ h model hom ↦ M.activeNormalRadical_effective h.2.2 model hom)
      goodReduction activeCone_systemTests K n hn (by omega)
  have four := (generic 4 le_rfl (by decide)).join ((thin 4 le_rfl (by decide)).join cone)
  have five := (generic 5 (by decide) le_rfl).join (thin 5 (by decide) le_rfl)
  apply ((shortRange.lift (ternaryQuadricsOrRankOneSection K n)).join (four.join five)).restrict
  rintro F geo ⟨eff,f,lo,hi,M,model,finite⟩
  by_cases three : withNormal F 3 (fun f _ ↦ 5≤f)
  · exact Or.inl (Or.inr three)
  right
  have active := M.activeNormalRadical_of_noTernary geo.1 eff three model
  rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
  · left
    by_cases gen : M.genericallyFinite
    · exact Or.inl ⟨M,model,finite,gen⟩
    rcases M.finiteBase_fourSmallImage_alternatives finite gen with a|a
    · exact Or.inr (Or.inl ⟨M,model,finite,a,active⟩)
    exact Or.inr (Or.inr ⟨M,model,finite,a,active⟩)
  right
  by_cases gen : M.genericallyFinite
  · exact Or.inl ⟨M,model,finite,gen⟩
  exact Or.inr ⟨M,model,finite,M.finiteBase_fiveSmallImage_thin finite gen,active⟩

end DimensionGrowth
