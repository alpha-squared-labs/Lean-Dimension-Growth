/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactPointGroups
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitAbsoluteModel

/-! Absolute compact cohomology of each unit chart on a single chosen
compactification, using the actual integral reductions before specialization. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2)) (odd : ringChar k ≠ 2) (i : Fin f)
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "s" => Spec.map (CommRingCat.ofHom ((chartMap (U)).comp MvPolynomial.C))
local notation "v" => freeChartProjection (U) f
local notation "P" => MvPolynomial.map (chartMap (U)) (E.freeVariablePolynomial h l)
include odd in
/-- Absolute compact cohomology on a nonempty unit chart vanishes in
every degree after the integral limit and any nontrivial character.
One compactification works for all characters, precisions, and degrees. -/
theorem unitChart_absoluteCompact_specialization [Nontrivial (chartRing (U))] :
    ∃ V : TauCeti.Compactification ((v) ≫ (s)), ∀ (d : ℕ) (ι : Coeff →+* ℂ)
      (ψ : AddChar k ℂ), ψ ≠ 1 →
      IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit (fourierIntegralLevelDiagram (k := k) (P) ⋙ fourierCompactModuleFunctor V.j (Integral k) d))) := by
  obtain ⟨V,fix⟩ := E.unitChart_absoluteRegular_action h l D odd i
  exact ⟨V, fun d ι ψ nt ↦ regularPhase_absoluteSpecialization (P) V fix d ι ψ nt⟩

end DimensionGrowth.Endpoint
