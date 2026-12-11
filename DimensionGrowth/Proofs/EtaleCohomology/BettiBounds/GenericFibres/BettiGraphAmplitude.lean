/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphRankModel
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteFibres

/-! A choice of compact ranks on bounded regular phases which need not extend
to polynomials on their affine closure. The two functions become coordinate
polynomials on their joint graph. The existing open and constructible compact
models continue to determine ranks wherever they apply. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier
namespace BettiPhaseGraph

variable {k : Type} [Field k] [Fintype k] {n b : ℕ}

theorem compactModule_above_dimension (A : Phase k 0 n) (size : A.bounded b) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) {d i : ℕ} (dim : affineDim (A.domain 0) ≤ d) (high : 2*d < i) :
    Limits.IsZero (compactModule A size odd ι ψ i) := by
  have cx := complexity_nullary A size
  exact geometricWeightedPolynomialCompactModule_above_dimension (coordinate 0) (coordinate 1) ⟨_,cx⟩
    (unit_nonzero A size) odd ι ψ ((dimension_le _ _ _ ⟨_,cx⟩).trans dim) high

end BettiPhaseGraph

variable {k : Type} [Field k] [Fintype k] {n p b d i : ℕ}

/-- Every branch used by the shared geometric realization, including regular
phases given only by local fractions, vanishes above twice the fibre dimension. -/
theorem geometricGraphRanks_above_dimension (seed : EtaleData) (ι : Coeff →+* ℂ)
    (A : Phase k p n) (size : A.bounded b) (z : Vec (Alg k) p) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (dim : affineDim (A.domain z) ≤ d) (high : 2*d < i) :
    ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ z i = 0 := by
  classical
  have zeroRank (M : ModuleCat.{0} Coeff) (van : Limits.IsZero M) : finrank Coeff M = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.mp van
    exact finrank_zero_of_subsingleton
  change geometricConstructiblePhaseRank _ _ _ _ _ _ = 0
  unfold geometricConstructiblePhaseRank
  split
  · exact zeroRank _ (ConstructiblePhaseModel.compactModule_above_dimension _ odd ι ψ dim high)
  change geometricOpenPhaseRank _ _ _ _ _ _ = 0
  unfold geometricOpenPhaseRank
  split
  · split
    · exact zeroRank _ (OpenPhaseModel.compactModule_above_dimension _ odd ι ψ dim high)
    unfold geometricKummerRank
    split
    · exact zeroRank _ (ConstructiblePhaseModel.signCompactModule_above_dimension _ _ _ odd ι ψ dim high)
    change BettiPhaseGraph.rank seed ι (A.geometricFibre z) ψ 0 i = 0
    unfold BettiPhaseGraph.rank
    have h : ringChar k ≠ 2 ∧ ∃ c, ((A.geometricFibre z).geometricFibre 0).bounded c :=
      ⟨odd,_,A.geometricFibre_bounded size z⟩
    rw [dite_eq_left h]
    exact zeroRank _ (BettiPhaseGraph.compactModule_above_dimension _ h.2.choose_spec odd ι ψ dim high)
  · rfl

/-- Only the sum of ranks in degrees through twice the ambient dimension
remains to be bounded on infinite, parameter-free fibres. -/
def InfiniteFibreBettiSum (H : EtaleData) : Prop :=
  ∀ n b : ℕ, ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (A : Phase k 0 n)
    (ψ : AddChar k ℂ), p₀ < ringChar k → A.bounded b → ψ ≠ 1 → (A.domain 0).Infinite →
      (∑ i ∈ Finset.range (2*n+1), H.rank A ψ 0 i) ≤ C

theorem uniformBetti_iff_infiniteFibreSum (seed : EtaleData) (ι : Coeff →+* ℂ) :
    let E := (seed.withBettiGraphRanks ι).withGeometricRanks ι
    Claim.uniformBetti E ↔ InfiniteFibreBettiSum E := by
  dsimp only
  rw [uniformBetti_iff_infiniteFibre]
  constructor
  · intro est n b
    obtain ⟨C,p,h⟩ := est n b
    exact ⟨C,p,fun k _ _ A ψ good size nt inf ↦ (h k A ψ good size nt inf).1⟩
  · intro est n b
    obtain ⟨C,p,h⟩ := est n b
    refine ⟨C,max 2 p,?_⟩
    intro k _ _ A ψ good size nt inf
    have dim := (affineDim_mono (Set.subset_univ (A.domain 0))).trans_eq (affineDim_univ n)
    exact ⟨h k A ψ ((le_max_right ..).trans_lt good) size nt inf,
      fun _ high ↦ geometricGraphRanks_above_dimension seed ι A size 0 (ne_of_gt ((le_max_left ..).trans_lt good))
        ψ dim high⟩

end DimensionGrowth
