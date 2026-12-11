/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleArithmeticChart
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank

/-! The shared realization on a principal fibre, including the open-curve
branch of the rank definition and every quadratic twist. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph ConstructiblePhaseModel EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (H : EtaleData) (ι : Coeff →+* ℂ)
    (A : Phase k m n) (ψ : AddChar k ℂ) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "S" => A.domain t
local notation "I" => vanishingIdeal Ω (S)
local notation "A₀" => fourierComponentRing (S)
variable (M : ConstructiblePhaseModel (k := k) (S) (A.value t)) (U : ConstructiblePhaseModel (k := k) (S) (A.unit t))

private theorem openGeometricAdditiveRank {k : Type} [Field k] [Fintype k] {m n : ℕ} (H : EtaleData)
    (ι : Coeff →+* ℂ) (A : Phase k m n) (ψ : AddChar k ℂ) (t : Vec (Alg k) m)
    (M : ConstructiblePhaseModel (k := k) (A.domain t) (A.value t)) (op : IsOpen M.locus) (odd : ringChar k ≠ 2)
    (one : ∀ x ∈ A.domain t, A.unit t x = 1) (i : ℕ) :
    (H.withGeometricRanks ι).rank A ψ t i = Module.finrank Coeff (M.compactModule odd ι ψ i) := by
  by_cases small : affineDim (A.domain t) ≤ 1
  · let C := fourierConstructibleCompactification (vanishingIdeal (Alg k) (A.domain t)) M.interiorOpen
    obtain ⟨lo,hi⟩ := M.geometricOpenModels_agree op Stacks.EtaleCohomology.properBaseChangeOverAlgClosed C odd ι ψ i
    rw [geometricRanks_low H ι A ψ t i small,geometricOpenRanks_eq H ι A ψ t i one (M.toOpenPhaseModel op)]
    exact (lo.some ≪≫ hi.some.symm).toLinearEquiv.finrank_eq
  · exact geometricRanks_constructible H ι A ψ t i odd (lt_of_not_ge small) one M

local notation "B" h:arg => Localization.Away (Ideal.Quotient.mk (I) h)
local notation "loc" h:arg => algebraMap (A₀) (B h)

/-- A single compactification realizes every shared geometric rank as the
degreewise character dimension on the principal chart. -/
theorem principalGeometricRank_character
    (M : ConstructiblePhaseModel (k := k) (S) (A.value t))
    (U : ConstructiblePhaseModel (k := k) (S) (A.unit t)) (g : Poly Ω n)
    (principal : ∀ z : zeroLocus Ω (I), z.val ∈ S ↔ eval z.val g ≠ 0)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ S, A.unit t x ≠ 0) :
    letI := ((algebraMap Ω (B g)).comp (algebraMap k Ω)).toAlgebra
    ∃ J : CompactificationOf (Over.mk (Spec.algebraMap Ω (B g))), ∀ i : ℕ,
      (H.withGeometricRanks ι).rank A ψ t i = Module.finrank (characterCoefficientField ι ψ)
        (arithmeticCharacterFieldSpace ι ψ ((loc g) M.phase) ((loc g) U.phase) J (i : ℤ)) := by
  let := ((algebraMap Ω (B g)).comp (algebraMap k Ω)).toAlgebra
  by_cases one : ∀ x ∈ S, A.unit t x = 1
  · obtain ⟨J,rank⟩ := principalAdditiveCharacterRanks M U g principal odd ι ψ one
    have op : IsOpen M.locus := (M.locus_eq_basicOpen_of_principal g principal) ▸
      (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (I) g)).isOpen
    exact ⟨J,fun i ↦ (openGeometricAdditiveRank H ι A ψ t M op odd one i).trans (rank i)⟩
  · obtain ⟨J,rank⟩ := principalSignedCharacterRanks M U g principal odd ι ψ nz
    exact ⟨J,fun i ↦ (geometricRanks_kummer H ι A ψ t i M U nz odd one).trans (rank i)⟩

end DimensionGrowth.Deligne
