/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourGeometricTwists
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! The joint degree supports of the actual geometric residual cubic in
`Claim.exceptionalFourOutputModel`. The rank operation is evaluated on a frozen six-variable phase. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.ExceptionalFour

def geometricStalkLayer (H : EtaleData) {k : Type} [Field k] [Fintype k]
    (G : Poly (Alg k) 4) (hom : G.IsHomogeneous 3) (ψ : AddChar k ℂ) (e i : ℕ) :
    Set (Vec (Alg k) 16) :=
  let T := maskedTwists k
  let P := twoEndpointResidualPolynomial (normal G hom)
  joint fun z ↦ {w | affineDim (T.domain z)=e ∧ H.rank (T.geometricTwist P z w) ψ 0 i≠0}

theorem geometricMaskedLayers (H : EtaleData) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) :
    ∃ B p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)], p₀ < ringChar k →
    ∀ (G : Poly (Alg k) 4) (hom : G.IsHomogeneous 3) (ψ : AddChar k ℂ), ψ≠1 →
      (∀ (e : Fin 4) (i : Fin 13), complexity (geometricStalkLayer H G hom ψ e i) B ∧
        codimAtLeast (geometricStalkLayer H G hom ψ e i) (segreNonoppositeRow (segreLayerRow e.castSucc i)).2) ∧
      ∀ (e : Fin 4) z,affineDim ((maskedTwists k).domain z)=e.val → ∀ w i, 11 < i →
        H.rank ((maskedTwists k).geometricTwist (twoEndpointResidualPolynomial (normal G hom)) z w) ψ 0 i=0 := by
  obtain ⟨A,size⟩ := maskedTwists_size
  obtain ⟨B,p₀,bounds⟩ := Twists.geometricTwist_support H fourier fibre 8 6 8 A 4
  refine ⟨B,p₀,?_⟩
  intro k _ _ _ large G hom ψ nt
  let K := Alg k
  let T := maskedTwists k
  let M := normal G hom
  let P := twoEndpointResidualPolynomial M
  have use := bounds k large T ψ nt (size k) (maskedTwists_finite k) P (twoEndpointPolynomial_degrees M).1
  constructor
  · intro e i
    let W (z : Vec K 8) := {w : Vec K 8 | H.rank (T.geometricTwist P z w) ψ 0 i ≠ 0}
    let S (z : Vec K 8) := {w : Vec K 8 | affineDim (T.domain z)=e.val ∧ w∈W z}
    obtain ⟨cx,localBounds⟩ := use e i
    have grade (z) (hit : (S z).Nonempty) : affineDim (T.domain z)=e.val := hit.choose_spec.1
    have eq (z) (hit : (S z).Nonempty) : S z=W z := by ext; exact and_iff_right (grade z hit)
    refine ⟨cx,jointDegreeLayer hom e i S cx ?_ ?_ ?_⟩
    · intro z hit
      exact (grade z hit).symm.le
    · intro z hit
      rw [eq z hit]
      exact (localBounds z (grade z hit)).1
    · intro e3 i6 z hit independent
      obtain rfl : e=3 := Fin.ext e3
      obtain rfl : i=6 := Fin.ext i6
      rw [eq z hit]
      apply (localBounds z (grade z hit)).2 rfl 4
      intro C top
      change 4 ≤ finrank K (outputDirections (T.D z) C)
      rw [show T.D z = segreEndpointCoefficients M (front (n:=4) z) from funext (maskedTwists_outputs G hom z)]
      exact (masked_topDirections G hom _ _ (T.domain z) ⟨_,T.baseFibre_complexity (size k) z⟩
        (fun q h ↦ ⟨h.1,h.2.1⟩) (grade z hit) C top).2 independent
  · intro e z dim w i high
    have cod := ((use e i).2 z dim).1
    rcases cod with empty | ⟨small,_⟩
    · by_contra nz
      exact Set.eq_empty_iff_forall_notMem.mp empty w nz
    · have := e.isLt
      omega

end DimensionGrowth.ExceptionalFour
