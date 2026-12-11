/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointOriginalRanks
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometricAmplitude

/-! The nonopposite geometric rank cutoffs bound the complete transform
on the original residue field, including all vanishing endpoint outputs. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- When the full incidence has dimension at most d, degrees above 2d
already vanish. In the remaining range the excision cutoffs act on the
original character. This includes the half-power saving on threefolds
away from the external rays and the degree-eight test on every fourfold. -/
theorem originalFourierBound (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (n f a : ℕ) :
    ∃ (p₀ : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H),n≤a → complexity E.openSet a →
      algebraicSet E.openSetᶜ → ∀ (U : Submodule (Alg k) (Vec (Alg k) 4)),
      ((endpointNormalForms E ind).base \ linearPoints U).Finite → (∀ x∈E.normalOpen,x∉U) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (h l : Vec k n) (d u : ℕ),
      let M := endpointNormalForms E ind
      let j := algebraMap k (Alg k)
      let h' := E.frame (extendVec j h)
      let v := normalCovector E.frame (extendVec j l)
      let w := tangentCovector E.frame (extendVec j l)
      dimAtMost (pairedDomain M E.normalOpen h'.2 v) d →
      (∀ i : ℕ,u < i → i ≤ 2*d → (8 ≤ i ∨ (6 ≤ i ∧ ¬(h'.2∈externalRays M U ∧ v=0))) ∧
        (base.withGeometricRanks ι).rank (retainedPhase M E (Fin.append h'.2 v) (Fin.append h'.1 w)) ψ 0 i=0) →
      ‖E.original ψ h l true‖≤C*residueSize k^((f:ℝ)-2+u/2) := by
  obtain ⟨q,C,pos,calcBound⟩ := orth a
  refine ⟨max 2 q,C,pos,?_⟩
  intro k _ _ high E ind size cx closed U fin off ψ nt h l d u M j h' v w dim van
  have odd : ringChar k≠2 := by omega
  have dom := reducedDomain E ind h l
  apply calcBound k (by omega) n f 4 E size cx closed ψ h l true u nt
  intro i hi
  by_cases large : 2*d < i
  · exact E.geometricRanks_reduced_above_dimension h l true ⟨_,cx⟩ base odd ι ψ (dom.symm ▸ dim) large
  obtain ⟨where_,zero⟩ := van i hi (le_of_not_gt large)
  exact (originalRank_nonzeroEndpoints base ι E ind odd ⟨_,cx⟩ U fin off ψ h l i where_).trans zero

end DimensionGrowth.LinePoint
