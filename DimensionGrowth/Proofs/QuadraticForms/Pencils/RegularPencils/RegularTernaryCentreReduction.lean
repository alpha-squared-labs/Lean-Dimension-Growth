/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreSupport
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedPhaseGraphRank

/-! The support estimate for any seed used to construct the common étale
data, and the precise odd top-degree clause left in `Claim.regularTernaryCentre`. -/
public noncomputable section
namespace DimensionGrowth.RegularTernaryCentre

variable {k : Type} [Field k] [Fintype k] {m : ℕ}

/-- On these bounded phases every common seed computes the same ranks in
every degree on the original geometric frequency space. -/
theorem seededRank_eq_reference (seed : EtaleData) (A : Mat (Alg k) m)
    (b : Fin m → Poly (Alg k) 3) (c : Poly (Alg k) 3) (v : Vec (Alg k) m)
    (σ a d : Alg k) (hσ : σ ≠ 0) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ)
    (w : Vec (Alg k) 3) (i : ℕ) :
    ((seed.withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks
      geometricCoefficientEmbedding).rank (phase A b c v σ a d) ψ w i =
      referenceEtale.rank (phase A b c v σ a d) ψ w i := by
  obtain ⟨B,size⟩ := phase_bounded A b c v σ a d hσ
  exact (Fourier.boundedPhase_graphRank _ size odd seed geometricCoefficientEmbedding ψ w i).trans
    (Fourier.boundedPhase_graphRank _ size odd referenceEtaleGraphSeed geometricCoefficientEmbedding ψ w i).symm

/-- First conjunct of `Claim.regularTernaryCentre`, including every common seed. -/
theorem seededRank_codimension (seed : EtaleData) (A : Mat (Alg k) m)
    (b : Fin m → Poly (Alg k) 3) (c : Poly (Alg k) 3) (v : Vec (Alg k) m)
    (σ a d : Alg k) (hσ : σ ≠ 0) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    ∀ i, codimAtLeast {w | ((seed.withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks
      geometricCoefficientEmbedding).rank (phase A b c v σ a d) ψ w i ≠ 0} (i-3) := by
  simp_rw [seededRank_eq_reference seed A b c v σ a d hσ odd ψ]
  exact referenceRank_codimension A b c v σ a d hσ odd ψ nt

/-- The odd-rank top-degree assertion with the original characteristic
threshold and all the hypotheses of the regular pencil contract. -/
@[expose] def oddTop : Prop :=
  ∀ m ≥ 7, ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (A : Mat (Alg k) m) (b : Fin m → Poly (Alg k) 3) (c : Poly (Alg k) 3) (ψ : AddChar k ℂ)
      (v : Vec (Alg k) m) (σ a d : Alg k), ψ ≠ 1 → A.IsSymm → A.det ≠ 0 → σ ≠ 0 →
      c.IsHomogeneous 3 → (∀ i, (b i).IsHomogeneous 2) →
      Odd m → ∀ w, referenceEtale.rank (phase A b c v σ a d) ψ w 6 = 0

/-- The full `Claim.regularTernaryCentre` assertion on the common witness is equivalent to the
single odd-rank top-degree statement on the reference geometric rank. -/
theorem regularTernaryCentre_iff_oddTop (seed : EtaleData) :
    Claim.regularTernaryCentre
      ((seed.withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks
        geometricCoefficientEmbedding) ↔ oddTop := by
  constructor
  · intro full m hm
    obtain ⟨p,h⟩ := full m hm
    refine ⟨max 2 p,?_⟩
    intro k _ _ hp A b c ψ v σ a d nt sym det nz hc hb hm w
    have hi : 2 < ringChar k := lt_of_le_of_lt (le_max_left ..) hp
    rw [← seededRank_eq_reference seed A b c v σ a d nz (Ne.symm (ne_of_lt hi)) ψ]
    exact (h k (lt_of_le_of_lt (le_max_right ..) hp) A b c ψ v σ a d nt sym det nz hc hb).2 hm w
  · intro top m hm
    obtain ⟨p,h⟩ := top m hm
    refine ⟨max 2 p,?_⟩
    intro k _ _ hp A b c ψ v σ a d nt sym det nz hc hb
    have hi : 2 < ringChar k := lt_of_le_of_lt (le_max_left ..) hp
    have odd := Ne.symm (ne_of_lt hi)
    refine ⟨seededRank_codimension seed A b c v σ a d nz odd ψ nt,?_⟩
    intro hm w
    change ((seed.withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks
      geometricCoefficientEmbedding).rank (phase A b c v σ a d) ψ w 6 = 0
    rw [seededRank_eq_reference seed A b c v σ a d nz odd ψ]
    exact h k (lt_of_le_of_lt (le_max_right ..) hp) A b c ψ v σ a d nt sym det nz hc hb hm w

end DimensionGrowth.RegularTernaryCentre
