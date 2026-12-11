/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternCoordinateRing
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierConstructibleSchemeDomain

/-! The bounded zero patterns on the whole reduced affine spectrum.
Counting vanishing tests gives a closed filtration in which each
individual pattern is both open and closed in its layer. -/

@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial Topology Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open FourierConstructibleCurve
set_option quotPrecheck false
variable {K : Type} [Field K] {n b : ℕ} (S : Set (Vec K n))
local notation "A" => (Poly K n ⧸ vanishingIdeal K S)
local notation "mk" => Ideal.Quotient.mk (vanishingIdeal K S)
local notation "D₀" f:arg => (PrimeSpectrum.basicOpen (mk f) : Set (PrimeSpectrum (A)))
variable (t z : Finset (Poly K n))

def primePattern (p : PrimeSpectrum (A)) := t.filter (fun f ↦ mk f ∈ p.asIdeal)

theorem primePattern_atPoint (x : zeroLocus K (vanishingIdeal K S)) :
    primePattern S t (affinePoint S x) = zeroPattern t x.val := by
  ext g
  rfl

private theorem subset_pattern {p : PrimeSpectrum (A)} (sub : z ⊆ t) :
    z ⊆ primePattern S t p ↔ ∀ f ∈ z, p ∉ D₀ f := by
  constructor
  · exact fun h f hf ↦ not_not.mpr (Finset.mem_filter.mp (h hf)).2
  · exact fun h f hf ↦ Finset.mem_filter.mpr ⟨sub hf,not_not.mp (h f hf)⟩

private theorem pattern_subset {p : PrimeSpectrum (A)} :
    primePattern S t p ⊆ z ↔ ∀ f ∈ t \ z, p ∈ D₀ f := by
  constructor
  · intro h f hf zero
    exact (Finset.mem_sdiff.mp hf).2 (h (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf).1,zero⟩))
  · intro h f hf
    by_contra out
    exact h f (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf).1,out⟩) (Finset.mem_filter.mp hf).2

theorem primePattern_eq_chart (sub : z ⊆ t) :
    {p | primePattern S t p = z} = (patternChart t z).schemeDomain S := by
  ext p
  simp only [patternChart,Chart.schemeDomain,Finset.toList_toFinset,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,
    Finset.mem_coe,Set.mem_ofPred_eq,← subset_pattern S t z sub,← pattern_subset S t z]
  exact ⟨fun h ↦ ⟨h.ge,h.le⟩,fun h ↦ Finset.Subset.antisymm h.2 h.1⟩

theorem primePattern_closedLevel (j : ℕ) : IsClosed {p | j ≤ (primePattern S t p).card} := by
  let pieces := t.powersetCard j
  have eq : {p | j ≤ (primePattern S t p).card} =
      ⋃ z ∈ pieces, ⋂ f ∈ z, (D₀ f)ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,Set.mem_compl_iff]
    constructor
    · intro h
      obtain ⟨z,hz,hj⟩ := Finset.exists_subset_card_eq h
      have sub := hz.trans (show primePattern S t p ⊆ t from Finset.filter_subset ..)
      exact ⟨z,Finset.mem_powersetCard.mpr ⟨sub,hj⟩,(subset_pattern S t z sub).mp hz⟩
    · rintro ⟨z,hz,zero⟩
      obtain ⟨sub,dim⟩ := Finset.mem_powersetCard.mp hz
      exact dim ▸ Finset.card_le_card ((subset_pattern S t z sub).mpr zero)
  rw [eq]
  exact isClosed_biUnion_finset fun _ _ ↦ isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    (PrimeSpectrum.basicOpen (mk f)).isOpen.isClosed_compl

theorem primePattern_clopen_layer (sub : z ⊆ t) :
    IsClopen {p : {p | (primePattern S t p).card = z.card} | primePattern S t p.val = z} := by
  let layer := {p | (primePattern S t p).card = z.card}
  let cell := {p : layer | primePattern S t p.val = z}
  have closed : cell = Subtype.val ⁻¹' (⋂ f ∈ z, (D₀ f)ᶜ) := by
    ext p
    simp only [cell,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_iInter,Set.mem_compl_iff,← subset_pattern S t z sub]
    exact ⟨fun h ↦ h.ge,fun h ↦ (Finset.eq_of_subset_of_card_le h p.property.le).symm⟩
  have op : cell = Subtype.val ⁻¹' (⋂ f ∈ t \ z, D₀ f) := by
    ext p
    simp only [cell,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_iInter,← pattern_subset S t z]
    exact ⟨fun h ↦ h.le,fun h ↦ Finset.eq_of_subset_of_card_le h p.property.ge⟩
  change IsClosed cell ∧ IsOpen cell
  refine ⟨closed ▸ IsClosed.preimage continuous_subtypeVal ?_,op ▸ IsOpen.preimage continuous_subtypeVal ?_⟩
  · exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦ (PrimeSpectrum.basicOpen (mk f)).isOpen.isClosed_compl
  · exact (t \ z).finite_toSet.isOpen_biInter fun f _ ↦ (PrimeSpectrum.basicOpen (mk f)).isOpen

/-- The bounded patterns found on the coordinate points cut out exactly
the selected constructible mask at all primes of the reduced closure. -/
theorem primePattern_domain [IsAlgClosed K] (cx : complexity S b) (zs : Finset (Finset (Poly K n)))
    (sub : zs ⊆ t.powerset) (mem : ∀ x, x ∈ S ↔ zeroPattern t x ∈ zs) :
    fourierSchemeDomain S cx = {p | primePattern S t p ∈ zs} := by
  have eq : {p | primePattern S t p ∈ zs} = ⋃ z ∈ zs, {p | primePattern S t p = z} := by ext p; simp
  have cons : IsConstructible {p | primePattern S t p ∈ zs} := by
    rw [eq]
    apply IsConstructible.biUnion zs.finite_toSet
    intro z hz
    rw [primePattern_eq_chart S t z (Finset.mem_powerset.mp (sub hz))]
    exact Chart.schemeDomain_constructible S _
  have point (x : zeroLocus K (vanishingIdeal K S)) : affinePoint S x ∈ fourierSchemeDomain S cx ↔
      primePattern S t (affinePoint S x) ∈ zs := by rw [affinePoint_mem_fourierSchemeDomain,primePattern_atPoint,mem]
  exact Set.Subset.antisymm
    (fourierSchemeDomain_subset_of_closedPoints S (fourierSchemeDomain_constructible _ cx) cons fun x ↦ (point x).mp)
    (fourierSchemeDomain_subset_of_closedPoints S cons (fourierSchemeDomain_constructible _ cx) fun x ↦ (point x).mpr)

end DimensionGrowth.BettiPhaseGraph
