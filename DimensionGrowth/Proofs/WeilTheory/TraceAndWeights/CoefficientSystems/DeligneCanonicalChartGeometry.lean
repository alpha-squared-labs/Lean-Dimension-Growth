/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalSupportCut
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior

/-! Relative interior of the canonical support cut on an arbitrary open
of the reduced affine closure. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.Deligne
open BettiPhaseGraph CurveMarkedIdeal FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (S : Set (Vec K n)) {Y : Scheme.{0}}
local notation "P" => Poly K n
local notation "I" => vanishingIdeal K S
local notation "A" => Spec (.of P)
local notation "Z" => Spec (.of (fourierComponentRing S))
local notation "cl" T:arg => zeroLocus K (vanishingIdeal K T)

def supportChartMap (π : Y ⟶ (Z)) : Y ⟶ (A) := π ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I)))

omit [IsAlgClosed K] in
theorem supportExterior_set (T : Set (Vec K n)) :
    (supportExterior K T).1 = (PrimeSpectrum.zeroLocus (vanishingIdeal K T : Set P))ᶜ := by
  change (PrimeSpectrum.zeroLocus ((vanishingIdeal K T).comap (MvPolynomial.map (algebraMap K K)) : Set P))ᶜ = _
  rw [Algebra.algebraMap_self,show MvPolynomial.map (σ := Fin n) (RingHom.id K) = RingHom.id _ from RingHom.ext MvPolynomial.map_id,Ideal.comap_id]

theorem supportChartMap_inClosure (π : Y ⟶ (Z)) (p : Y) :
    supportChartMap S π p ∉ supportExterior K S := by
  change _ ∉ (supportExterior K S).1
  rw [supportExterior_set]
  apply not_not.mpr
  intro f h
  change Ideal.Quotient.mk (I) f ∈ (π p).asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr h]
  exact Ideal.zero_mem _

/-- On any such chart the first retained leaf is precisely the entire
marked open of the original constructible model. -/
theorem supportChartMap_firstInterior {b : ℕ} (cx : complexity S b)
    (π : Y ⟶ (Z)) [IsOpenImmersion π] :
    interior (π ⁻¹' fourierSchemeDomain S cx) =
      supportChartMap S π ⁻¹' (supportExterior K ((cl S) \ S)).1 := by
  obtain ⟨t,zs,count,degree,sub,_,rule⟩ := boundedZeroPatterns cx
  let W := polynomialPatternLocus t zs
  let j := PrimeSpectrum.comap (Ideal.Quotient.mk (I))
  have points (x : Vec K n) : parameterPoint (aeval x) ∈ W ↔ x ∈ S := by
    rw [rule x]
    rfl
  have cons := polynomialPatternLocus_constructible t zs sub
  have eqZ := closure_of_coordinates W cons S points
  have ran : Set.range j = closure W := by
    rw [eqZ]
    simpa only [Ideal.mk_ker] using range_comap_of_surjective _ (Ideal.Quotient.mk (I)) Ideal.Quotient.mk_surjective
  let B := closure W ∩ Wᶜ
  have consZ : IsConstructible (closure W) :=
    ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible isClosed_closure.isOpen_compl).of_compl
  have ptsB (x : Vec K n) : parameterPoint (aeval x) ∈ B ↔ x ∈ ((cl S) \ S) := by
    change (_ ∈ closure W ∧ _ ∉ W) ↔ _
    rw [eqZ]
    exact Iff.and Iff.rfl (not_congr (points x))
  have eqB := closure_of_coordinates B (consZ.inter cons.compl) _ ptsB
  have mask : fourierSchemeDomain S cx = j ⁻¹' W := primePattern_domain S t cx zs sub rule
  have interior_eq : interior (fourierSchemeDomain S cx) = j ⁻¹' (closure B)ᶜ := by
    rw [mask,interior_eq_compl_closure_compl]
    change (closure (j ⁻¹' Wᶜ))ᶜ = _
    rw [(PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).isEmbedding.closure_eq_preimage_closure_image,
      Set.image_preimage_eq_range_inter,ran]
    rfl
  rw [← π.isOpenEmbedding.isOpenMap.preimage_interior_eq_interior_preimage π.continuous,interior_eq,supportExterior_set,← eqB]
  rfl

end DimensionGrowth.Deligne
