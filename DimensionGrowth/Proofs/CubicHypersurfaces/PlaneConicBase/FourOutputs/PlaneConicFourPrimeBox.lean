/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedRows

/-! The original integer box at the two prime ideals in the marked
four-output conic case of the count for a maximal linear singular component. -/
public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth.PlaneConicFour
open EllipticArtinSchreier

theorem markedPrimeBox (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (budget : Claim.arithmeticDisplacementBudget)
    (ruled : RuledMarkedStrata) (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 8≤n) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)),
      I∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : J∈primeDyad K (B^(5/4:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → residualFamily G →
          CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) := by
  apply quarterScale_sameOpenPrimeBox budget K n hn (fun _ _ F ↦ residualFamily F)
    (fun _ _ F s ↦ MarkedResidue F s) (fun D ↦ D.quarter) _
    (originalLowSupport n) _ (originalOppositeRows n hn) (markedQuarterRows base ι orth fourier ruled n)
  obtain ⟨b,p,C,pos,build⟩ := residueSingle base ι orth n
  refine ⟨b,p,C,pos,?_⟩
  rintro k _ _ F high geo ⟨cod,shape⟩
  obtain ⟨D,estimate⟩ := build k F high geo cod shape
  refine ⟨D,fun ψ l nt ↦ ?_⟩
  change ‖singleFT ψ (centered D.endpoint.F {y | geomGrid D.endpoint.openSet y}) l‖≤_
  rw [←singleEndpoint_original_eq_centeredFT D.endpoint ψ nt]
  exact estimate ψ l nt

end DimensionGrowth.PlaneConicFour
