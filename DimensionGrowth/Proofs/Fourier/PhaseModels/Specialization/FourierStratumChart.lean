/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPresentedStratumCompact
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFiniteFibres
import all DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFiniteFibres
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiReducedPatternPresentation
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineConstructibleCoordinates

/-! Coordinate points and dimension of the reduced affine equation model
used to bound the Fourier support on an admitted constructible stratum. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph CurveMarkedIdeal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (Vec K n)) (t v : Finset (Poly K n)) (sub : v ⊆ t)
    (admit : ∀ y, zeroPattern t y = v → y ∈ S)
local notation "Q" => fourierComponentRing S
local notation "R" => Poly K (n+1) ⧸ (patternIdeal t v).radical
local notation "q" => Ideal.Quotient.mkₐ K (vanishingIdeal K S)
local notation "φ" => reducedPatternMap t v S sub admit
local notation "x" => fun i : Fin n ↦ (φ) ((q) (X i))

/-- The source coordinates distinguish the geometric points of the
reduced equation model and send each of them into the admitted domain. -/
theorem reducedPattern_coordinatePoints :
    Function.Injective (fun a : (R) →ₐ[K] K ↦ a ∘ (x)) ∧
    ∀ a : (R) →ₐ[K] K, a ∘ (x) ∈ S := by
  constructor
  · intro a b eq
    have eq' : a.comp (φ) = b.comp (φ) :=
      affinePresentationCoordinates_injective (q) Ideal.Quotient.mk_surjective eq
    apply evaluation_injective (K := K)
    apply (IsPreimmersion.isEmbedding (Spec.map (CommRingCat.ofHom (φ).toRingHom))).injective
    exact congrArg parameterPoint eq'
  · intro a
    let q' := Ideal.Quotient.mkₐ K (patternIdeal t v).radical
    let y := fun i : Fin (n+1) ↦ a (q' (X i))
    have ev : aeval y = a.comp q' := by ext i; simp [y]
    have van : y ∈ zeroLocus K (patternIdeal t v) := by
      intro F hF
      change aeval y F = 0
      rw [ev,AlgHom.comp_apply]
      exact (congrArg a (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical hF))).trans (map_zero _)
    have coords : a ∘ (x) = Fin.init y := by
      funext i
      change a ((φ) (Ideal.Quotient.mk _ (X i))) = a (q' (X i.castSucc))
      rw [reducedPatternMap_mk,rename_X]
      rfl
    exact coords ▸ admit _ (point_pattern t v sub y van)

include sub admit in
/-- A reduced locally closed stratum has dimension at most the coordinate
dimension of the original domain, including when the stratum is empty. -/
theorem reducedPattern_dimension_le : topologicalKrullDim (Spec (.of (R))) ≤ affineDim S := by
  let f := Spec.map (CommRingCat.ofHom (φ).toRingHom)
  apply (IsPreimmersion.isEmbedding f).isInducing.topologicalKrullDim_le.trans
  change topologicalKrullDim (PrimeSpectrum (Q)) ≤ ringKrullDim (Q)
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le

end DimensionGrowth.Fourier
