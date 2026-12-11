/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStrata
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerUnitChart
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityLocallyClosedCompactModule

/-! For a locally closed geometric stratum the locus of the chosen phase
model is open in its reduced closure. For a principal open its interior is
the spectrum of the expected localization, also on the Kummer unit chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.ConstructiblePhaseModel
open FourierConstructibleCurve Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S u)
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "I" => vanishingIdeal Ω S

/-- Compute the constructible scheme locus from its geometric evaluation
points whenever the proposed locus is open in the reduced closure. -/
theorem locus_eq_open_of_points (O : TopologicalSpace.Opens (PrimeSpectrum (A)))
    (points : ∀ z : zeroLocus Ω (I), z.val ∈ S ↔ affinePoint S z ∈ O) : M.locus = (O : Set (PrimeSpectrum (A))) := by
  have cons : IsConstructible (O : Set (PrimeSpectrum (A))) := (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible O.isOpen
  exact Set.Subset.antisymm
    (fourierSchemeDomain_subset_of_closedPoints S M.constructible cons
      (fun z hz ↦ (points z).mp ((M.membership z).mp hz)))
    (fourierSchemeDomain_subset_of_closedPoints S cons M.constructible
      (fun z hz ↦ (M.membership z).mpr ((points z).mpr hz)))

/-- Every individual descended closed difference is already open in its
reduced closure. The actual additive and signed cuts on such a stratum may
therefore use their canonical extension-by-zero comparisons. -/
theorem locus_isOpen_of_closedDifference {E : Type} [Field E] [Algebra E Ω]
    (C : Ideal (Poly E n) × Ideal (Poly E n)) (presentation : S = closedDifference C) : IsOpen M.locus := by
  let V (J : Ideal (Poly E n)) : Set (Vec Ω n) :=
    {x | ∀ f ∈ J, eval₂Hom (algebraMap E Ω) x f = 0}
  have closed (J : Ideal (Poly E n)) : algebraicSet (V J) := by
    refine Set.Subset.antisymm (fun z hz f hf ↦ ?_) (zeroLocus_vanishingIdeal_le _)
    apply (eval₂_eq_eval_map (algebraMap E Ω) z f).trans
    exact hz _ (fun x hx ↦ (eval₂_eq_eval_map (algebraMap E Ω) x f).symm.trans (hx f hf))
  exact M.isOpen_locus_of_algebraicDifference (closed C.1) (closed C.2) presentation

variable (g : Poly (Alg k) n)
local notation "g₀" => Ideal.Quotient.mk (I) g
variable (principal : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) S), z.val ∈ S ↔ eval z.val g ≠ 0)

include principal in
/-- At every prime the phase support agrees with the principal open. -/
theorem locus_eq_basicOpen_of_principal : M.locus = (PrimeSpectrum.basicOpen (g₀) : Set _) :=
  M.locus_eq_open_of_points _ (fun z ↦ principal z)

include principal in
/-- The geometric Kummer unit chart selects the pullback of the same principal open. -/
theorem unitChartLocus_eq_basicOpen_of_principal : M.unitChartLocus =
    (PrimeSpectrum.basicOpen (algebraMap (A) M.unitChart (g₀)) : Set (PrimeSpectrum M.unitChart)) := by
  rw [unitChartLocus,M.locus_eq_basicOpen_of_principal g principal]
  rfl

/-- The exact affine chart of the interior in the shared geometric model. -/
def principalInteriorIso : Spec (.of (Localization.Away (g₀))) ≅ M.interiorOpen.toScheme :=
  IsOpenImmersion.isoOfRangeEq (Spec.algebraMap (A) (Localization.Away (g₀))) M.interiorOpen.ι (by
    rw [Scheme.Opens.range_ι]
    change _ = interior M.locus
    rw [M.locus_eq_basicOpen_of_principal g principal,(PrimeSpectrum.basicOpen (g₀)).isOpen.interior_eq]
    exact PrimeSpectrum.localization_away_comap_range _ _)

theorem principalInteriorIso_fac : (M.principalInteriorIso g principal).hom ≫ M.interiorOpen.ι =
    Spec.algebraMap (A) (Localization.Away (g₀)) := IsOpenImmersion.isoOfRangeEq_hom_fac ..

/-- The exact affine chart of the interior after localization at the unit. -/
def principalUnitInteriorIso :
    Spec (.of (Localization.Away (algebraMap (A) M.unitChart (g₀)))) ≅ M.unitChartInterior.toScheme :=
  IsOpenImmersion.isoOfRangeEq (Spec.algebraMap M.unitChart (Localization.Away _)) M.unitChartInterior.ι (by
    rw [Scheme.Opens.range_ι]
    change _ = interior M.unitChartLocus
    rw [M.unitChartLocus_eq_basicOpen_of_principal g principal,(PrimeSpectrum.basicOpen _).isOpen.interior_eq]
    exact PrimeSpectrum.localization_away_comap_range _ _)

theorem principalUnitInteriorIso_fac : (M.principalUnitInteriorIso g principal).hom ≫ M.unitChartInterior.ι =
    Spec.algebraMap M.unitChart (Localization.Away (algebraMap (A) M.unitChart (g₀))) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac ..

end DimensionGrowth.ConstructiblePhaseModel
