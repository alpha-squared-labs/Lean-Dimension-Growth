/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineFiniteWeightReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyPartialBlocks

/-! The remaining twelve-coordinate estimate of the quadric-span count in effective rank nine is needed only
for a singular Hessian and one of two prescribed systems of high partial
derivatives. The maximal linear component alternative is the existing `Claim.maximalLinearComponent`
input to `Claim.nineVariableQuadricSpan`. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- All shape data refer to the same arithmetic quotient equation and
weights. The additional rank-seven bound can be checked over the entire
geometric coordinate space defined by its support threshold. -/
def nineStructuredHeavyFrame {K : Type} [Field K] [NumberField K] (F : Poly K 12) (A : ℝ) : Prop :=
  ∃ (G : Poly K 9) (w : Vec ℝ 9) (p : Fin 9), quotientFrame F A G w ∧
    (∀ i,w i≤w p) ∧ 149/228 < w p ∧ G.degreeOf p=1 ∧
    (∀ j,G.degreeOf j=1 → 75/19<∑ i ∈ Finset.univ.erase j,w i) ∧
    (∀ x : Vec (Alg K) 9, supportedAtWeight w (1/76) x → (hessian (geometric G) x).rank≤7) ∧
    let σ := Tuple.sort w
    let u := w ∘ σ
    u 0+2*u 4≤1 ∧ 17/38<u 3 ∧ 18/19<u 6 ∧
      (nineBinaryHeavyPartials G σ ∨ (u 2<1/19 ∧ 17/19<u 5 ∧ nineTernaryHeavyPartials G σ))

/-- For every ground-field frame, either its original cubic has an `Claim.maximalLinearComponent`
component, or the full original Hessian drops rank and this very frame
exhibits one of the two small systems of quadrics. -/
theorem nineHeavyFrame_structured {K : Type} [Field K] [NumberField K] {F : Poly K 12} {A : ℝ}
    (geo : geoForm 3 F) (eff : effective F=9) (cod : singularCodim F 3)
    (heavy : nineHeavyQuotientFrame F A) (nonlinear : ¬spanCase F 4) :
    (∀ x : Vec (Alg K) 12,(hessian (geometric F) x).rank≤8) ∧ nineStructuredHeavyFrame F A := by
  refine ⟨nineHeavyFrame_originalHessian geo eff heavy,?_⟩
  obtain ⟨G,w,p,frame,largest,_,degree,expensive⟩ := heavy
  have noFive := le_of_not_gt (fun h ↦ nonlinear (nineWeightedFiveSpace_originalSpan geo frame cod h))
  obtain ⟨L,onto,values,weights,vertex,box⟩ := frame
  have g := surjectiveQuotient_geoForm L onto geo values
  have r := (surjectiveQuotient_effective L onto values).symm.trans eff
  obtain ⟨large,ranks⟩ := nineHeavyWeights_hessianRanks g r weights p largest (expensive p degree)
  exact ⟨G,w,p,⟨L,onto,values,weights,vertex,box⟩,largest,large,degree,expensive,fun x ↦ (ranks x).2,
    noFive,nineHeavy_partialBlocks g.1 r weights p largest (expensive p degree) noFive⟩

/-- Ten and eleven original coordinates retain their previous estimate.
In twelve the only further counting input concerns the two structured
partial systems, with a geometric rank cap on the original equation. -/
theorem nineVariableQuadricSpan_of_structuredHeavyTwelve
    (seven : Claim.cubicSevenfolds) (ind : Claim.fixedFamilyInduction) (strong : Claim.strongCoefficientCutoff)
    (flags : Claim.descendedQuadricFlag) (sectionBound : Claim.invariantVertexSmallHeight)
    (det : Claim.hessianFlagHeight) (boxes : Claim.boxesAndGrid) (linear : Claim.maximalLinearComponent)
    (lower : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → n ≤ 11 →
      ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ nineRemainingPositiveFlag F ∧ effective F=9 ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)))
    (twelve : ∀ (K : Type) [Field K] [NumberField K] (A : ℝ), 1 < A →
      ∃ M ≥ (1:ℝ), withEpsilon K 12 (fun F B ↦ nineRemainingPositiveFlag F ∧ effective F=9 ∧
        coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ¬spanCase F 4 ∧
        (∀ x : Vec (Alg K) 12,(hessian (geometric F) x).rank≤8) ∧ nineStructuredHeavyFrame F A)) :
    Claim.nineVariableQuadricSpan := by
  apply nineVariableQuadricSpan_of_remainingPositiveFlags_heavyTwelve seven ind strong flags sectionBound det boxes lower
  intro K _ _ A unit
  obtain ⟨M,large,rest⟩ := twelve K A unit
  refine ⟨M,large,((linear K 12).union rest).monoFamily ?_⟩
  rintro F B geo ⟨flag,eff,cap,free,frame⟩
  by_cases lin : spanCase F 4
  · exact Or.inl ⟨by decide,flag.1,lin⟩
  exact Or.inr ⟨flag,eff,cap,free,lin,nineHeavyFrame_structured geo eff flag.1 frame lin⟩

end DimensionGrowth
