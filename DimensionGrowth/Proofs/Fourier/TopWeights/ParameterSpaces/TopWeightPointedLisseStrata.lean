/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightComponentStrata
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightSmoothSelectedOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalCurvePiece
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightRankOnePrincipalPiece

/-! Reduction of `Claim.detectTopWeight` to its arithmetic weight on the smooth lisse locus.
The same principal chart contains the rational marked point, carries all
the original compact rows, and has bounded degree in the original coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth
open Deligne DimensionGrowth.Fourier DimensionGrowth.Fourier.FiniteParameterChart EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 650000

local notation "loc" I:arg g:arg => Localization.Away (Ideal.Quotient.mk (I) (g))

/-- Only the arithmetic weight piece on a smooth geometrically connected
chart remains. The chosen rational point has positive weight multiplicity. -/
@[expose] def PointedLisseTopWeightInput (H : EtaleData) (ι : Coeff →+* ℂ) : Prop :=
  ∀ {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ) (i : ℕ),
    ringChar k ≠ 2 → ψ ≠ 1 → A.bounded b → A.definedOver → i ≤ 2*n →
    ∀ (K : IntermediateField k (Alg k)), FiniteDimensional k K → Finite K →
    ∀ (I : Ideal (Poly K p)) (g : Poly K p) (d : ℕ),
      let f := Spec.algebraMap K (loc I g)
      let S := principalParameterLocus (k:=k) I g
      0 < d → SmoothOfRelativeDimension d f → ConnectedSpace (Spec (.of (loc I g))) →
      ConnectedSpace ↥(Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap K (Alg K))))) →
      (∀ j, ConstructibleSignedCompactLissity ι ψ A j S) → (∀ z ∈ S, ∀ j > i, H.rank A ψ z j = 0) →
      (¬ ∀ z ∈ S, H.weightRank A ψ z i i = 1) → ∀ a : (loc I g) →ₐ[K] K, H.weightRank A ψ
        (extendVec (algebraMap K (Alg k)) (principalPolynomialPointsEquiv I g a).val) i i ≠ 0 →
        TopWeightPiece H A ψ i d S

/-- If the new smooth cut misses the highest weight, that cut itself
is already a zero piece. Otherwise spread a positive point and the chart
out over a common finite field without enlarging the geometric degree. -/
theorem principalRefinements_of_pointedLisse (H : EtaleData) (ι : Coeff →+* ℂ)
    (trace : Claim.traceAndWeights H) (arithmetic : PointedLisseTopWeightInput H ι) : TopWeightPrincipalRefinements H := by
  classical
  intro b c
  obtain ⟨N,chart⟩ := uniformSmoothSelectedPrincipalRefinement ι b c
  refine ⟨N,?_⟩
  intro k _ _ p n A ψ i odd nt size desc degree C d cx closed prime dim pos h nh bh _ cut _
  let J := vanishingIdeal (Alg k) C
  have : J.IsPrime := prime
  obtain ⟨v,hv,nv,bv,sm,selected⟩ := chart k p n A ψ odd size nt C d cx closed prime dim h nh bh
  have inside : points J v ⊆ points J h := fun z hz ↦ ⟨hz.1,fun zero ↦
    hz.2 (zero_dvd_iff.mp (zero ▸ map_dvd (eval z) hv))⟩
  refine ⟨v,nv,bv,inside,?_⟩
  by_cases hit : ∃ z ∈ points J v, H.weightRank A ψ z i i ≠ 0
  · obtain ⟨z,on,live⟩ := hit
    have : IsDomain (loc J v) := Localization.Away.isDomain (fun eq ↦ nv (Ideal.Quotient.eq_zero_iff_mem.mp eq))
    obtain ⟨K,fd,fin,I,g,eq,sg,conn,gconn,a,coord⟩ :=
      smoothPointedPrincipalParameter_descent J v d sm z on.1 on.2
    have same : principalParameterLocus (k:=k) I g = points J v := eq
    rw [← same]
    by_cases one : ∀ w ∈ principalParameterLocus (k:=k) I g, H.weightRank A ψ w i i = 1
    · let _ : Fintype K := Fintype.ofFinite K
      have : Smooth (Spec.algebraMap K (loc I g)) := SmoothOfRelativeDimension.smooth d _
      exact rankOnePrincipalTopWeightPiece H trace A ψ odd desc size nt i I g d one
    apply arithmetic A ψ i odd nt size desc degree K fd fin I g d pos sg conn gconn
      (same.symm ▸ selected v dvd_rfl nv) (fun y hy ↦ cut y (inside (same ▸ hy))) one a
    rwa [coord]
  · exact Or.inl (fun z hz ↦ not_ne_iff.mp (fun ne ↦ hit ⟨z,hz,ne⟩))

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H₀" => ((σ).withBettiGraphRanks ι).withGeometricRanks ι

/-- The fourth-moment implication on the shared arithmetic ranks, leaving
only the weight calculation on marked smooth lisse charts. -/
theorem arithmeticSeed_detectTopWeight_of_pointedLisse (trace : Claim.traceAndWeights (H₀))
    (arithmetic : PointedLisseTopWeightInput (H₀) ι) : Claim.detectTopWeight (H₀) :=
  arithmeticSeed_detectTopWeight_of_principalRefinements raw ι trace
    (principalRefinements_of_pointedLisse (H₀) ι trace arithmetic)

end DimensionGrowth
