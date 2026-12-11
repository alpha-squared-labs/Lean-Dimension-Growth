/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationConductor
public import TauCeti.RingTheory.DiscreteValuationRing.Different
public import TauCeti.RingTheory.DiscreteValuationRing.Invariant
import TauCeti.RingTheory.Valuation.RamificationGroup
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.RingTheory.LocalRing.FixedPoints.Basic

/-! Hilbert's different formula for the invariant valuation ring of every
subgroup of a geometric decomposition group. -/
public noncomputable section
open IsLocalRing
open scoped WithZero Classical
namespace DimensionGrowth.Fourier
open TauCeti.IsLocalRing EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 800000
variable {F N : Type} [Field F] [Field N] [Algebra F N] [FiniteDimensional F N]
  (w : Valuation N ℤᵐ⁰)
local notation "O" => w.valuationSubring
local notation "D₀" => (O).decompositionSubgroup F
local notation "V₀" => (O).comap (algebraMap F N)
variable [closed : IsAlgClosed (IsLocalRing.ResidueField (w.valuationSubring.comap (algebraMap F N)))]
local notation "Fix" H:arg => FixedPoints.subalgebra ℤ (↥(O)) H

include closed in
/-- At a geometric place the fixed ring of every subgroup of the decomposition
group surjects on the full residue field, regardless of wild ramification. -/
theorem subgroupFixedResidue_surjective (H : Subgroup (D₀)) :
    Function.Surjective (ResidueField.map (algebraMap (Fix H) (O))) := by
  let b := placeInclusion (F := F) (O)
  have onto := (IsAlgClosed.ringHom_bijective_of_isIntegral _
    (placeResidueMap_isIntegral (F := F) (O))).surjective
  intro z
  obtain ⟨t,ht⟩ := onto z
  obtain ⟨u,rfl⟩ := residue_surjective t
  let a : Fix H := ⟨b u, fun g ↦ Subtype.ext (g.val.val.commutes (u : F))⟩
  exact ⟨residue (Fix H) a, ht⟩

variable [IsDiscreteValuationRing (↥w.valuationSubring)]
include closed in
/-- For every subgroup of the decomposition group the different of the chosen
valuation ring over its invariant DVR is computed by intersections with the very
same lower filtration. -/
theorem subgroupFixedDifferent_eq_hilbert (H : Subgroup (D₀)) :
    differentIdeal (Fix H) (O) = maximalIdeal (O) ^
      (∑ᶠ i : ℕ, (Nat.card ((ramificationGroup (D₀) (O) (i:ℤ)).subgroupOf H) - 1)) := by
  have onto := subgroupFixedResidue_surjective w H
  have : Algebra.IsSeparable (ResidueField (Fix H)) (ResidueField (O)) :=
    ⟨fun t ↦ by
      obtain ⟨u,rfl⟩ := onto t
      exact isSeparable_algebraMap u⟩
  have : SMulCommClass H (Fix H) (O) := ⟨fun g b a ↦ by
    change g • (b.val*a) = b.val*(g • a)
    rw [smul_mul',show g • b.val = b.val from b.property g]⟩
  have := TauCeti.FixedPoints.isGaloisGroup_subalgebra ℤ (O) H
  rw [TauCeti.differentIdeal_eq_pow_maximalIdeal_of_separable_residue (Fix H) (O) H]
  simp only [subgroupOf_ramificationGroup]

end DimensionGrowth.Fourier
