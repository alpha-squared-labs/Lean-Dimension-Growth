/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalUnits

/-! The original principal affine chart also presents the interior in the
Kummer unit chart, since its unit is invertible on the principal open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.ConstructiblePhaseModel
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
local notation "B" => U.unitChart
local notation "φ" => algebraMap (A) (R)
local notation "j₀" => Spec.algebraMap (A) (R)
local notation "j₁" => Spec.algebraMap (A) (B)

def unitToPrincipal : (B) →+* (R) :=
  IsLocalization.Away.lift (S := B) (g := φ) U.phase (U.principalChart_phaseUnit g principal nz)
local notation "ρ" => U.unitToPrincipal g principal nz
local notation "w" => Spec.map (CommRingCat.ofHom (ρ))

theorem unitToPrincipal_apply (a : A) : (ρ) (algebraMap (A) (B) a) = (φ) a :=
  IsLocalization.Away.lift_eq ..

theorem unitToPrincipal_fac : (w) ≫ (j₁) = (j₀) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (U.unitToPrincipal_apply g principal nz)))

theorem unitToPrincipal_open : IsOpenImmersion (w) := by
  have : IsOpenImmersion ((w) ≫ (j₁)) := (U.unitToPrincipal_fac g principal nz) ▸ inferInstanceAs (IsOpenImmersion (j₀))
  exact IsOpenImmersion.of_comp _ (j₁)

include principal nz in
/-- The principal chart in the original coordinates maps isomorphically onto
the actual interior used by the signed coefficient. -/
def principalToUnitInterior : Spec (.of (R)) ≅ U.unitChartInterior.toScheme := by
  letI := unitToPrincipal_open U g principal nz
  apply IsOpenImmersion.isoOfRangeEq (w) U.unitChartInterior.ι
  rw [Scheme.Opens.range_ι]
  change Set.range (w) = interior (j₁ ⁻¹' U.locus)
  rw [U.locus_eq_basicOpen_of_principal g principal,((PrimeSpectrum.basicOpen (g₀)).isOpen.preimage (j₁).continuous).interior_eq]
  ext x
  have rangeEq : Set.range (j₀) = (PrimeSpectrum.basicOpen (g₀) : Set (PrimeSpectrum (A))) := PrimeSpectrum.localization_away_comap_range _ _
  rw [← rangeEq]
  have fac (z : Spec (.of (R))) : (j₁) ((w) z) = (j₀) z :=
    congrArg (fun f : Spec (.of (R)) ⟶ Spec (.of (A)) ↦ f z) (U.unitToPrincipal_fac g principal nz)
  exact ⟨fun ⟨z,h⟩ ↦ ⟨z,(fac z).symm.trans (congrArg (j₁) h)⟩,
    fun ⟨z,h⟩ ↦ ⟨z,(j₁).isOpenEmbedding.injective ((fac z).trans h)⟩⟩

theorem principalToUnitInterior_fac : (U.principalToUnitInterior g principal nz).hom ≫ U.unitChartInterior.ι = (w) := by
  let := unitToPrincipal_open U g principal nz
  exact IsOpenImmersion.isoOfRangeEq_hom_fac ..

end DimensionGrowth.ConstructiblePhaseModel
