/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerUnitChart

/-! For a closed geometric fibre the support occupies the entire reduced
chart. Localizing at its nowhere-vanishing Kummer function preserves that
chart, including its coordinate ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.ConstructiblePhaseModel
open FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u : Vec (Alg k) n → Alg k}
    (U : ConstructiblePhaseModel (k := k) S u)
    (closed : zeroLocus (Alg k) (vanishingIdeal (Alg k) S) = S)
local notation "B" => fourierComponentRing S

include closed in
theorem locus_eq_univ_of_closed : U.locus = Set.univ := by
  apply Set.Subset.antisymm (Set.subset_univ _)
  exact fourierSchemeDomain_subset_of_closedPoints S .univ U.constructible fun x _ ↦
    (U.membership x).mpr (closed.le x.property)

include closed in
theorem phase_isUnit_of_closed (nz : ∀ x ∈ S, u x ≠ 0) : IsUnit U.phase := by
  have allOpen : (Set.univ : Set (PrimeSpectrum (B))) ⊆ PrimeSpectrum.basicOpen U.phase :=
    fourierSchemeDomain_subset_of_closedPoints S .univ PrimeSpectrum.isConstructible_basicOpen fun x _ ↦ by
      have hx := closed.le x.property
      change evaluation S x U.phase ≠ 0
      rw [U.evaluation_eq x hx]
      exact nz x.val hx
  by_contra h
  obtain ⟨m,hm,mem⟩ := exists_max_ideal_of_mem_nonunits h
  let p : PrimeSpectrum (B) := ⟨m,hm.isPrime⟩
  exact (allOpen (Set.mem_univ p)) mem

/-- The geometric unit chart of a closed fibre is its original coordinate
ring through the localization map used by the Kummer cohomology. -/
def closedUnitChartEquiv (nz : ∀ x ∈ S, u x ≠ 0) : (B) ≃ₐ[(B)] U.unitChart :=
  IsLocalization.atUnits (B) (Submonoid.powers U.phase) (S := U.unitChart)
    ((Submonoid.powers_le.mpr (U.phase_isUnit_of_closed closed nz)))

theorem closedUnitChartEquiv_apply (nz : ∀ x ∈ S, u x ≠ 0) (a : B) :
    U.closedUnitChartEquiv closed nz a = algebraMap (B) U.unitChart a := rfl

include closed in
theorem unitChartLocus_eq_univ_of_closed : U.unitChartLocus = Set.univ := by
  unfold unitChartLocus
  rw [U.locus_eq_univ_of_closed closed,Set.preimage_univ]

end DimensionGrowth.ConstructiblePhaseModel
