/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalBoundaryExcision
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramCompact

/-! Comparison of annihilated sheaves which agree on every marked chart,
and compact cohomology of a regular level over its common coefficient ring. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k]
variable {R : Type} [CommRing R] {n e N : ℕ} {S : Set (Vec (Alg k) n)}
  (dim : affineDim S = ↑(e+1)) {P : Poly (Alg k) n}
local notation "I₀" => {C | topComponent S C (e+1)}
local notation "U₀" => Spec (.of (fourierComponentRing S))
local notation "M₀" => ModuleCat.{0} R

/-- The two annihilated sheaves may be over a common integral coefficient
ring. It suffices to compare their restrictions to the marked charts. -/
theorem fourierCompactCompare_of_chartAnnihilator
    (y : (I₀) → Fin (e+1) → Poly (Alg k) n) (t : (I₀) → Fin (e+1)) (g : (I₀) → Poly (Alg k) (e+1))
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C))
    {X : Scheme.{0}} (j : (U₀) ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of (Alg k))) [IsProper f]
    (bound : FourierFiniteTypeDimensionBound (Alg k) e) (G F : Sheaf (U₀).smallEtaleTopology (M₀))
    (chartIso : ∀ C, let pull := arithmeticPullback (fourierChartInClosure dim C (y C) (g C)) (M₀)
      Nonempty (pull.obj G ≅ pull.obj F))
    (m : ℕ) (pos : 0 < m) (annG : m • 𝟙 G = 0) (annF : m • 𝟙 F = 0)
    (q : ℕ) (high : 2*e ≤ q) : Nonempty (compactCohomology j G (q+2) ≃+ compactCohomology j F (q+2)) := by
  let v C := fourierChartInClosure dim C (y C) (g C)
  have : ∀ C, IsOpenImmersion (v C) := fun C ↦ ((charts C).ambientPrincipal dim C.property).choose_spec.choose_spec.2.2.1
  let split (L : Sheaf (U₀).smallEtaleTopology (M₀)) (ann : m • 𝟙 L = 0) :=
    fourierOriginalClosure_compactProductOfAnnihilator dim y t g charts j f bound L m pos ann q high
  refine ⟨(split G annG).trans ((AddEquiv.piCongrRight fun C ↦ ?_).trans (split F annF).symm)⟩
  let H := extensionByZero (v C ≫ j) R ⋙ sheafCompose X.smallEtaleTopology
    (forget₂ (M₀) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ (q+2)
  exact (H.mapIso (chartIso C).some).addCommGroupIsoToAddEquiv

variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A]
    (r : A) {X : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]

/-- On every finite level, forgetting to the common group-ring coefficients
and then taking compact cohomology retains the actual additive group. -/
def fourierIntegralRegularLevelCompact (n d : ℕ) :
    compactCohomology j ((fourierIntegralLevelDiagram (k := k) r).obj ⟨n⟩) d ≃+
      compactCohomology j (levelSheaf r (finiteEtale_fibre k A r).1 n) d := by
  let L := levelSheaf r (finiteEtale_fibre k A r).1 n
  let H := sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} (Integral k)) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} _ d
  exact (H.mapIso (fourierCompactRestrictionIso j (modPow k n) L)).addCommGroupIsoToAddEquiv

end DimensionGrowth
