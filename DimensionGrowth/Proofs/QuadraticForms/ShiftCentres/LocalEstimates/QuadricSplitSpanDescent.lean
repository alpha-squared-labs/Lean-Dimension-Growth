/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointSplitFlagSection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! For a split marked endpoint pair the first span is rational: a
conjugate with the same first divisor cannot be the other span. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem SplitQuadricEndpointPair.span_descends {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n)
    {A S : Submodule (Alg k) (Vec (Alg k) n)} {H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 4) (width : finrank (Alg k) S+3=n)
    (pair : SplitQuadricEndpointPair (geometric F) A S (baseSpace H) 4) :
    baseSpace (planeFieldPoints k S)=S := by
  let g := geometricPlaneAction (K:=k) n
  have eff : effective (geometric F)=n := (effective_baseChange (E:=Alg k) F).trans full
  obtain ⟨Z,T,only⟩ := quadricExceptionalEndpoint_spans_of_flag_of_odd (hom.map _) eff flag width
    pair.radicalRank _ pair.firstHyperplane pair.firstOff pair.firstFactor
  have a := only _ _ _ flag width
  have b := only _ _ _ pair.otherFlag pair.otherWidth
  have distinct : (pair.otherSpan : Set (Vec (Alg k) n)) ≠ (S : Set (Vec (Alg k) n)) := fun eq ↦ pair.distinctSpans (SetLike.coe_injective eq)
  apply baseSpace_of_galoisStable S
  intro σ
  have nf : normalFlag (geometric F) (g σ A) (g σ S) (baseSpace H) 4 :=
    geometricPlaneAction_baseSpace σ H ▸ normalFlag_conjugate σ F flag
  have c := only _ _ _ nf (by rw [geometricPlaneAction_finrank,width])
  have van : ∀ d∈g σ A, ∀ x∈pair.first, eval x (polar (geometric F) d)=0 := by
    rintro _ ⟨v,hv,rfl⟩ x hx
    obtain ⟨t,ht,rfl⟩ := (pair.firstStable σ).symm ▸ (show x∈(pair.first : Set _) from hx)
    exact (conjugatePolar_eval σ F v t).trans ((congrArg σ (pair.firstFactor _ hv _ ht)).trans σ.map_zero)
  have notOther := quadricEndpoint_distinctSpans_of_distinctFactors (hom.map _) eff nf pair.otherFlag
    ((geometricPlaneAction_finrank σ A) ▸ pair.radicalRank) pair.first pair.second pair.firstHyperplane
    pair.secondHyperplane pair.distinctFactors van pair.secondFactor
  change (g σ S : Set (Vec (Alg k) n)) = (S : Set (Vec (Alg k) n))
  have notSet : (g σ S : Set (Vec (Alg k) n))≠(pair.otherSpan : Set (Vec (Alg k) n)) := fun eq ↦ notOther (SetLike.coe_injective eq)
  rcases a with h|h <;> rcases b with h'|h' <;> rcases c with h''|h'' <;> grind

end DimensionGrowth
