/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagSquareScalarMoment
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularGeometricWeightFive
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularGeometricWeightFive
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPairIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarSliceMoment
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection

/-! Geometric weight-five support, including every extension-valued scalar
triple of the single-square rank-six model. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The joint weight-five locus on the sixth-rank-zero open is constructible
with uniform complexity for the square-output family. Every fixed geometric triple cuts out a locus of
dimension at most five in the nine frequencies. -/
theorem geometricSquareWeightFive (moment : Claim.squareOutputMoment) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (A : Mat k 6),A.IsSymm → A.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    squareScalarShape B c → ∀ (ψ : AddChar k ℂ), 3<ringChar k → ψ≠1 →
    let Z := scalarFamily A B c
    complexity (weightFiveSupport Z ψ) b ∧ ∀ (a : Vec (Alg k) 3), a 0≠0 →
      codimAtLeast {w : Vec (Alg k) (6+3) | Fin.append a w∈weightFiveSupport Z ψ} 4 := by
  obtain ⟨D,pos,cap⟩ := geometricSquareScalarMoment moment
  obtain ⟨b,applyMoment⟩ := weightFive_geometry_of_sliceMoments
  exact ⟨b,fun k _ _ A sym det B c hb hc shape ψ char nt ↦ applyMoment k A B c hb hc ψ (by omega) nt D pos
    (fun E _ _ _ _ ι ↦ cap k E ι ψ nt char A sym det B c hb hc shape)⟩

/-- The actual weight-five scalar strata in the original displacement and
frequency project with codimension four minus the scalar dimension loss.
The same strata bound the number of original scalar pairs over each point. -/
theorem projectedSquareWeightFive (moment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata := projectScalarStrata) : ∃ (C : ℝ) (b : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)]
    (A : Mat k 6),A.IsSymm → A.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    squareScalarShape B c → ∀ (ψ : AddChar k ℂ),3<ringChar k → ψ≠1 →
    ∀ (F : Poly (Alg k) (6+3)),F.IsHomogeneous 3 → ∀ t : ℕ,t≤2 →
    let T := pairIncidence F (weightFiveSupport (scalarFamily A B c) ψ)
    let V := {z | (T z).Nonempty ∧ affineDim (T z)=t}
    complexity V b ∧ codimAtLeast V (4-(2-t)) ∧ ∀ z∈V,CardBound {s : Vec k 2 | geomGrid (T z) s} (C*residueSize k^t) := by
  obtain ⟨d,size⟩ := geometricSquareWeightFive moment
  obtain ⟨C,b,projection⟩ := pairIncidence_project d projection
  refine ⟨C,b,?_⟩
  intro k _ _ _ A sym det B c hb hc shape ψ high nt F cubic t ht
  obtain ⟨cx,cs⟩ := size k A sym det B c hb hc shape ψ high nt
  exact projection k F cubic _ cx 4 (by decide) (fun σ ρ p ns ↦ cs ![σ,ρ,p] ns) t ht

end DimensionGrowth.NineRegular
