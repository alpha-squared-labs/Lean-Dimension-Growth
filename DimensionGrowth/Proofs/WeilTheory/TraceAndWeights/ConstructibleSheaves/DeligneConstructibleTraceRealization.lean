/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueTraceRealization
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneParameterSupportPowers
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleRowTrace
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions

/-! The point count and the powers of the original compact Frobenius obey
the same open-closed decomposition over the parameter residue field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 750000

private theorem affineChart_hasCompactification {F B : Type} [Field F] [CommRing B] [Algebra F B]
    [Algebra.FiniteType F B] : Nonempty (CompactificationOf (Over.mk (Spec.algebraMap F B))) := by
  let f := Spec.algebraMap F B
  have : LocallyOfFiniteType f := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsLocallyNoetherian (Spec (.of B)) := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsSeparated f := inferInstanceAs (IsSeparated (Spec.algebraMap F B))
  exact IsCofiltered.nonempty

private def polynomialUnitCompactification {F : Type} [Field F] {n : ℕ} (I : Ideal (Poly F n)) (Q : Poly F n) :
    CompactificationOf (Over.mk (Spec.algebraMap F (Localization.Away (Ideal.Quotient.mk I Q)))) := by
  have : Algebra.FiniteType F (Localization.Away (Ideal.Quotient.mk I Q)) :=
    Algebra.FiniteType.trans (S := Poly F n ⧸ I) inferInstance inferInstance
  exact affineChart_hasCompactification.some

theorem polynomialFibrePowerTraces (ι : Coeff →+* ℂ) : PolynomialFibrePowerTraces ι := by
  intro k _ _ m n A ψ odd desc size _ t _ _ M U P Q eqP eqQ nz p a _ _ card hp
  obtain ⟨b,bound⟩ := size
  let J := polynomialUnitCompactification (residueClosureIdeal A t) Q
  refine ⟨J,?_⟩
  intro E _ _ _ j z same
  subst t
  have hP := (residueClosureRingMap_class A (extendVec j.toRingHom z) P).symm.trans eqP
  have hQ := (residueClosureRingMap_class A (extendVec j.toRingHom z) Q).symm.trans eqQ
  let := (parameterFieldEmbedding j z).toRingHom.toAlgebra
  exact (residueSupportRows_extensionSum j A desc z M U P Q hP hQ odd bound ψ).trans
    (parameterSupportTree_extensionTrace j A z U P Q eqQ odd nz J ι ψ p a card hp).symm

theorem polynomialFibreSpectra (seed : EtaleData) (ι : Coeff →+* ℂ) : RemainingPolynomialFibreSpectra seed ι :=
  polynomialFibreSpectra_of_powerTraces seed ι (polynomialFibrePowerTraces ι)

/-- Frobenius traces and weights for the shared realization. At each point over a finite
extension, the Frobenius eigenvalues give the signed trace, geometric ranks and integral weight
multiplicities.

This uses the extension-field power traces of bounded Artin–Schreier phases with an optional
quadratic Kummer twist over fields of odd characteristic. Deligne's weight theorems apply to
general mixed complexes.

P. Deligne, *La conjecture de Weil. II* (1980), Theorems 3.3.1 and 3.4.1(ii) and Corollary 3.3.4.
For the Grothendieck trace formula with ℓ-adic coefficients, see the Stacks Project, Tag 03V2. -/
theorem referenceEtale_traceAndWeights : Claim.traceAndWeights referenceEtale :=
  referenceEtale_traceAndWeights_of_powerTraces (polynomialFibrePowerTraces geometricCoefficientEmbedding)

end DimensionGrowth.Deligne
