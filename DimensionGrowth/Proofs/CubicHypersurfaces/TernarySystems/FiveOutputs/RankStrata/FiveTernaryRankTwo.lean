/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryProjectionRankFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoRows
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows

/-! The elementary rank-two-centre branch on the original eight
coordinates. Its rows apply with no deleted endpoints. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Every geometric projection from a rank-two centre satisfies
the quarter-scale rows on the original variables. The proof uses finite
character sums and bounded-degree point counting. -/
theorem fiveTernary_rankTwo_nonoppositeRows :
    ∃ (b : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (F : Poly k 8),
      F.IsHomogeneous 3 → geomNormal F 3 5 (ternaryProjectionRank 2) → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      rows (fun u : Vec k (8+8) ↦ if front u=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) (front u) (back u)) fiveTernaryNonoppositeTable b C := by
  obtain ⟨C,b,cp,use⟩ := fiveTernary_rankTwo_frameRows
  refine ⟨16+b,C,cp,?_⟩
  intro k _ _ _ F hom geo ψ nt
  obtain ⟨e,H,M,r,g,out,res,form⟩ := fiveTernary_projectionRank_rationalFrame 2 F hom geo
  have all := use k F e H M r g out res form ψ nt
  apply rows_linearPullback_of_norm_le (LinearMap.id : Vec k 16 →ₗ[k] Vec k 16) Function.surjective_id all
  intro u
  by_cases h : front (m:=8) (n:=8) u=0 <;> simp [h]

/-- The original deletion interface can take the empty set. Its choice
precedes the character, and the characteristic cutoff is absolute. -/
theorem fiveTernary_rankTwo_deletedRows :
    ∃ (b : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8),
      3<ringChar k → F.IsHomogeneous 3 → geomNormal F 3 5 (ternaryProjectionRank 2) →
      ∃ Z : Set (Vec (Alg k) 8), complexity Z 8 ∧ codimAtLeast Z 2 ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 →
        rows (fun u : Vec k (8+8) ↦ if front u=0 then 0 else
          scalarPiece ψ F {x|¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front u) (back u))
          fiveTernaryNonoppositeTable b C := by
  obtain ⟨b,C,cp,use⟩ := fiveTernary_rankTwo_nonoppositeRows
  refine ⟨b,C,cp,?_⟩
  intro k _ _ F char hom model
  let : NeZero (2:k) := ⟨fun z ↦ (by omega : ¬ringChar k≤2)
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using z)))⟩
  refine ⟨∅,⟨by decide,[],by simp,by simp,by simp⟩,Or.inl rfl,?_⟩
  intro ψ nt
  simpa [geomGrid] using use k F hom model ψ nt

end DimensionGrowth
