/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerCoverSelectorPullback
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerMaskedCompactShapiro

/-! The square-root cover used by the quadratic permutation coefficient is
the open inverse image of the unit locus in the original cover closure. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth.Twists
open FourierConstructibleCurve KummerSign EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {p n m b c : ℕ} (T : Twists k p n m)
  (z : Vec (Alg k) p) (size : T.size b) (odd : ringChar k ≠ 2)
local notation "S₀" => T.domain z
local notation "Y₀" => T.kummerCover.domain z
local notation "A" => fourierComponentRing (S₀)
local notation "B" => fourierComponentRing (Y₀)
local notation "u" => Ideal.Quotient.mk (vanishingIdeal (Alg k) (S₀)) (T.kummerUnitPolynomial z)
local notation "L" => Localization.Away (u)
local notation "w₀" => algebraMap (A) (L) (u)
local notation "π" => Spec.map (CommRingCat.ofHom (T.kummerClosurePull z).toRingHom)
local notation "d₀" => Spec.algebraMap (A) (L)
local notation "π₀" => Spec.algebraMap (L) (Cover (w₀))

def kummerUnitIntoClosure : Spec (.of (Cover (w₀))) ⟶ Spec (.of (B)) :=
  letI := (T.kummerClosurePull z).toRingHom.toAlgebra
  Spec.map (CommRingCat.ofHom (EllipticHalving.baseChartRingMap (T.kummerUnitChartCoverEquiv z size odd)))

theorem kummerUnitIntoClosure_square : IsPullback (T.kummerUnitIntoClosure z size odd) (π₀) (π) (d₀) := by
  let := (T.kummerClosurePull z).toRingHom.toAlgebra
  exact AffineEtaleStalk.etaleChartBasePullback (T.kummerUnitChartCoverEquiv z size odd)

instance kummerUnitIntoClosure_open : IsOpenImmersion (T.kummerUnitIntoClosure z size odd) :=
  MorphismProperty.of_isPullback (T.kummerUnitIntoClosure_square z size odd).flip
    (inferInstance : IsOpenImmersion (d₀))

theorem kummerUnitIntoClosure_range :
    Set.range (T.kummerUnitIntoClosure z size odd) = (π) ⁻¹' Set.range (d₀) := by
  let sq := T.kummerUnitIntoClosure_square z size odd
  calc
    _ = Set.range (pullback.fst (π) (d₀)) := by
      rw [← sq.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp]
      have onto : Function.Surjective sq.isoPullback.hom := sq.isoPullback.hom.homeomorph.surjective
      exact onto.range_comp _
    _ = _ := Scheme.Pullback.range_fst _ _

theorem kummerDomain_in_unitChart :
    fourierSchemeDomain (S₀) (T.baseFibre_complexity size z) ⊆ Set.range (d₀) := by
  change fourierSchemeDomain (S₀) (T.baseFibre_complexity size z) ⊆ Set.range (PrimeSpectrum.comap (algebraMap (A) (L)))
  rw [PrimeSpectrum.localization_away_comap_range (L) (u)]
  apply fourierSchemeDomain_subset_of_closedPoints (S₀) (fourierSchemeDomain_constructible _ (T.baseFibre_complexity size z))
    PrimeSpectrum.isConstructible_basicOpen
  intro x hx
  have mem := (affinePoint_mem_fourierSchemeDomain (S₀) (T.baseFibre_complexity size z) x).mp hx
  exact T.kummerUnitPolynomial_nonzero z size x.val mem

theorem kummerCoverDomain_in_unitChart (cover : T.kummerCover.size c) :
    fourierSchemeDomain (Y₀) (T.kummerCover.baseFibre_complexity cover z) ⊆
      Set.range (T.kummerUnitIntoClosure z size odd) := by
  rw [T.kummerUnitIntoClosure_range z size odd,
    T.kummerClosure_mask z (T.baseFibre_complexity size z) (T.kummerCover.baseFibre_complexity cover z)]
  exact Set.preimage_mono (T.kummerDomain_in_unitChart z size)

end DimensionGrowth.Twists
