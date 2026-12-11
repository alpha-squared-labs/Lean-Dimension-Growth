/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreTopChart
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreReduction

/-! The original ternary regular-centre assertion on the common étale witness. -/
public noncomputable section
namespace DimensionGrowth.RegularTernaryCentre

/-- On every odd finite field, the degree-six reference rank of the
original phase vanishes at every geometric frequency in odd rank. -/
theorem referenceRank_oddTop {k : Type} [Field k] [Fintype k] {m : ℕ}
    (A : Mat (Alg k) m) (b : Fin m → Poly (Alg k) 3) (c : Poly (Alg k) 3)
    (v : Vec (Alg k) m) (σ a d : Alg k) (hσ : σ ≠ 0) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (hm : Odd m) (w : Vec (Alg k) 3) :
    referenceEtale.rank (phase A b c v σ a d) ψ w 6 = 0 := by
  let := Localization.Away.isDomain (maskPolynomial_ne_zero a d)
  obtain ⟨r,et,V,ranks,_⟩ := referenceGauss_signedRanks A b c v σ a d hσ odd ψ nt
  exact (ranks w 6).trans (gaussChart_oddTopRank a d odd m hm _ et (V w) geometricCoefficientEmbedding ψ)

/-- The characteristic threshold two suffices in the odd top-degree clause. -/
theorem regularTernaryCentre_oddTop : oddTop := by
  intro m _
  refine ⟨2,?_⟩
  intro k _ _ hp A b c ψ v σ a d nt _ _ hσ _ _ hm w
  exact referenceRank_oddTop A b c v σ a d hσ (Ne.symm (ne_of_lt hp)) ψ nt hm w

/-- Both parts of `Claim.regularTernaryCentre` hold on the common geometric rank realization
constructed from every seed. -/
theorem regularTernaryCentre (seed : EtaleData) :
    Claim.regularTernaryCentre
      ((seed.withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks geometricCoefficientEmbedding) :=
  (regularTernaryCentre_iff_oddTop seed).2 regularTernaryCentre_oddTop

/-- The regular ternary centre estimates on `referenceEtale`. -/
theorem referenceEtale_regularTernaryCentre : Claim.regularTernaryCentre referenceEtale :=
  regularTernaryCentre referenceEtaleGraphSeed

end DimensionGrowth.RegularTernaryCentre
