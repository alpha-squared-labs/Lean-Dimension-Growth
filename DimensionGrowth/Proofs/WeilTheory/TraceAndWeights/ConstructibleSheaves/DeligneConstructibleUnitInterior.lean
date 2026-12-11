/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleOpenChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiFixedSupportTests

/-! The interior of a constructible phase is unchanged geometrically on
the Kummer unit chart. This also applies to open subsets of the reduced
closure which require more than one principal coordinate chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.ConstructiblePhaseModel
open FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u v : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
    (nz : ∀ x ∈ S, u x ≠ 0)
local notation "A" => fourierComponentRing S
local notation "j" => Spec.algebraMap (A) U.unitChart

include nz in
theorem locus_subset_phaseBasicOpen : U.locus ⊆ (PrimeSpectrum.basicOpen U.phase : Set (PrimeSpectrum (A))) := by
  apply fourierSchemeDomain_subset_of_closedPoints S U.constructible PrimeSpectrum.isConstructible_basicOpen
  intro x hx
  have h := (U.membership x).mp hx
  change evaluation S x U.phase ≠ 0
  rw [U.evaluation_eq x h]
  exact nz x.val h

include nz in
private theorem interior_range_eq :
    Set.range M.interiorOpen.ι.base = Set.range (U.unitChartInterior.ι ≫ (j)).base := by
  rw [Scheme.Opens.range_ι]
  change _ = Set.range ((j).base ∘ U.unitChartInterior.ι.base)
  rw [Set.range_comp,Scheme.Opens.range_ι]
  change interior M.locus = (j).base '' interior ((j).base ⁻¹' U.locus)
  rw [locus_eq_of_same_support M U,← (j).isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
    (j).continuous,Set.image_preimage_eq_inter_range]
  symm
  apply Set.inter_eq_left.mpr
  change interior U.locus ⊆ Set.range (PrimeSpectrum.comap (algebraMap (A) U.unitChart))
  rw [PrimeSpectrum.localization_away_comap_range U.unitChart U.phase]
  exact interior_subset.trans (U.locus_subset_phaseBasicOpen nz)

/-- The additive interior and the signed interior have the same scheme in
the reduced closure. -/
def interiorToUnitInteriorIso : M.interiorOpen.toScheme ≅ U.unitChartInterior.toScheme :=
  IsOpenImmersion.isoOfRangeEq M.interiorOpen.ι (U.unitChartInterior.ι ≫ (j)) (interior_range_eq M U nz)

theorem interiorToUnitInteriorIso_fac :
    (interiorToUnitInteriorIso M U nz).hom ≫ U.unitChartInterior.ι ≫ (j) = M.interiorOpen.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac ..

end DimensionGrowth.ConstructiblePhaseModel
