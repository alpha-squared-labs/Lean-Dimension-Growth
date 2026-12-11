/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineNonsingularOutputCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! Original projective counting for the two Hessian branches in
the quadric-span count in effective rank nine with a single nonsingular binary output. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A rank-six flag suffices by itself. In the exceptional rank-five
case the radical derivatives are multiples of the square of the
normal equation. Both give the count on the original projective
points, with constants uniform in all the geometric flags. -/
theorem nineBinaryHessianBranches_projective (det : Claim.hessianFlagHeight) (sectionCount : Claim.invariantVertexSmallHeight)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=9 ∧ singularCodim F 3 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      shortFree F (M*B) ∧ ∃ (H : Submodule K (Vec K n)) (A E S : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        normalFlag (geometric F) A S (baseSpace H) R ∧ finrank (Alg K) S+3=n ∧
        oneBinaryOutput (geometric F) E S (baseSpace H) ∧ (R=6 ∨ (R=5 ∧
          ∃ l : Vec (Alg K) n →ₗ[Alg K] Alg K, baseSpace H=l.ker ∧
            ∀ a∈A, ∃ c : Alg K, ∀ x, eval x (polar (geometric F) a)=c*(l x)^2))) := by
  obtain ⟨M,hm,estimate⟩ := nineNonsingularOutput_projective det sectionCount K n hn
  refine ⟨M,hm,?_⟩
  intro η pos
  obtain ⟨C,hC,count⟩ := estimate η pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨effectiveNine,cod,low,free,H,A,E,S,R,flag,width,out,shape⟩
  apply count F geo B big
  refine ⟨effectiveNine,cod,low,free,?_,H,E,S,out,width⟩
  have gf : (geometric F).IsHomogeneous 3 := geo.1.map _
  rcases shape with rfl | ⟨rfl,l,hyper,squares⟩
  · exact nineVariable_rankSixHessian gf flag out
  · exact nineVariable_rankFiveHessian_of_radicalSquares gf ((effective_baseChange F).trans effectiveNine)
      flag width out l hyper squares

end DimensionGrowth
