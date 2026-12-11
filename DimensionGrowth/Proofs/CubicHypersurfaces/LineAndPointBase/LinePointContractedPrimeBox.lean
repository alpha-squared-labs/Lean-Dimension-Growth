/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourOriginalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedProjectedFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedPrimeBudget
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.QuarterScaleSameOpenPrimeBox
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AdmissibleOpenPolynomial

/-! The nonzero surface fibre in the count with a base line and isolated points at the two chosen
prime ideals. All masks and transforms refer to the same descended marked quotient. -/
public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

theorem contractedQuarterRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (n b : ℕ) :
    QuarterScaleMarkedRows n (fun _ _ F ↦ contractedFamily F) (fun _ _ F s ↦ ContractedResidue F s)
      (fun D ↦ D.quarter) b := by
  obtain ⟨a,p,C,pos,_,rows⟩ := PlaneConicFour.genericOriginalRows base ι orth fourier b 16
  refine ⟨a,max 2 p,C,finiteSupportTable PlaneConicFour.originalRow,pos,?_,?_⟩
  · intro a ha
    obtain ⟨i,rfl⟩ := (finiteSupportTable_mem _ _).mp ha
    exact PlaneConicFour.originalRow_quarter i
  intro k _ _ F D high _ ψ nt
  have odd : ringChar k≠2 := by omega
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨frame⟩ := D.projectedFrame
  have empty : complexity (∅ : Set (Vec (Alg k) 16)) 16 := ⟨by decide,[],by simp,by simp,by simp⟩
  exact rows k (by omega) D.endpoint frame D.admissible.1 (admissibleOpen_complement_algebraic D.admissible)
    ∅ ∅ empty (Or.inl rfl) empty (Or.inl rfl) ψ nt (D.emptyBoundary _ frame.independent ψ)

theorem contractedPrimeBox (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 8≤n) :
    ∃ c > (0:ℝ), ∃ (p : ℕ) (B₀ : ℝ), ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)),
      I∈primeDyad K (B^(3/4:ℝ)) → ∀ (big : J∈primeDyad K (B^(5/4:ℝ))), I≠J →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ (F : Poly (𝓞 K) n), F.IsHomogeneous 3 → map (Ideal.Quotient.mk I) F≠0 →
        p<ringChar (𝓞 K ⧸ J) → let G := map (Ideal.Quotient.mk J) F
        geoForm 3 G → contractedFamily G →
          CardBound (zeroBox (map (algebraMap (𝓞 K) K) F) B) (c*B^((n:ℝ)-2)) :=
  quarterScale_sameOpenPrimeBox budget K n hn (fun _ _ F ↦ contractedFamily F)
    (fun _ _ F s ↦ ContractedResidue F s) (fun D ↦ D.quarter) (contractedQuarterSingle base ι orth n)
    (contractedOriginalLowSupport n) _ (contractedOriginalOppositeRows n hn) (contractedQuarterRows base ι orth fourier n)

end DimensionGrowth.LinePoint
