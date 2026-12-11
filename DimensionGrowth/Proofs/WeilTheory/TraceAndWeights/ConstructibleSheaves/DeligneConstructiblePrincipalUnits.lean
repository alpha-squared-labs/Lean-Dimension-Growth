/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleOpenChart

/-! A nowhere-vanishing regular unit becomes invertible on the principal
localization of the original reduced closure. The localization is nontrivial on a nonempty domain. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.ConstructiblePhaseModel
open FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u : Vec (Alg k) n → Alg k}
    (U : ConstructiblePhaseModel (k := k) S u) (g : Poly (Alg k) n)
    (principal : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) S), z.val ∈ S ↔ eval z.val g ≠ 0)
    (nz : ∀ x ∈ S, u x ≠ 0)
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "g₀" => Ideal.Quotient.mk (vanishingIdeal Ω S) g
local notation "R" => Localization.Away (g₀)
include U principal in
theorem principalChart_nontrivial : Nontrivial (R) := by
  obtain ⟨x,hx⟩ := U.inhabitedDomain
  let z : zeroLocus Ω (vanishingIdeal Ω S) := ⟨x,zeroLocus_vanishingIdeal_le S hx⟩
  have live : IsUnit (evaluation S z (g₀)) := ((principal z).mp hx).isUnit
  exact (IsLocalization.Away.lift (S := R) (g := (evaluation S z).toRingHom) (g₀) live).domain_nontrivial

include principal nz in
theorem principalChart_phaseUnit : IsUnit (algebraMap (A) (R) U.phase) := by
  apply (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (S := R) (f := g₀) (g := U.phase)).mp
  change (PrimeSpectrum.basicOpen (g₀) : Set (PrimeSpectrum (A))) ⊆ _
  rw [← U.locus_eq_basicOpen_of_principal g principal]
  apply fourierSchemeDomain_subset_of_closedPoints S U.constructible PrimeSpectrum.isConstructible_basicOpen
  intro z hz
  have hs := (U.membership z).mp hz
  change evaluation S z U.phase ≠ 0
  rw [U.evaluation_eq z hs]
  exact nz z.val hs

end DimensionGrowth.ConstructiblePhaseModel
