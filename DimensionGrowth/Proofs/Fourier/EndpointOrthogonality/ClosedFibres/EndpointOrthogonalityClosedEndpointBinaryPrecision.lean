/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointBinaryBounds
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointGeometricPrecision

/-! The original finite coefficient tower over the full closed parameter.
The same scalar binary comparison serves every character and precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {n t : ℕ} (E : Endpoint k n 1 t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "V" => E.closedIncidenceCompactification h l D (alg := E.closedIncidenceAlgebra h l D)

/-- Tag 095T on one sheaf, extension by zero of the constant binary line on
the absolute projective model, with its actual incidence parameter map. -/
abbrev closedIncidenceBinaryProperComparison (d : ℕ) : Prop :=
  letI : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  binaryCompactProperComparison (Alg k) (R) d

variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]
    (a : ℕ)
local notation "Λ" => Level k a
local notation "M" => ModuleCat.{0} (Λ)
local notation "ψ" => universal k (ZMod (2^a))
local notation "F" => E.freeChartCharacter h l (Z) (Λ) (ψ)
local notation "L" => E.closedIncidenceTateSheaf h l D (ψ)

private theorem regularAnnihilator (z : Level k a) : (2^a) • z = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2^a)),ZMod.natCast_self,zero_smul]

/-- Every original regular precision vanishes off degree two over the whole
masked parameter scheme once the binary compact comparison holds in the
one degree under consideration. -/
theorem closedIncidenceOriginal_regularOff (d : ℕ) (off : d+1 ≠ 2)
    (proper : E.closedIncidenceBinaryProperComparison h l D (d+1)) :
    IsZero ((chartCompactHigherImage (V) (Λ) (d+1)).obj (F)) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : Finite (Λ) := finite_level k a
  exact E.closedIncidenceOriginal_offOfBinary h l D (ψ) a (regularAnnihilator a) d
    (binaryProper_offBound (Alg k) (R) d off proper)

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶
    Spec (.of (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))))
local notation "Φ" => (Scheme.pointSmallEtale (S := (B)) (Ω := Ω) s).sheafFiber (A := M)

/-- One degree-two mod-two comparison suffices for the top additive
stalk at all regular precisions and at all separably closed points. -/
@[no_expose] def closedIncidenceOriginal_regularTop (proper : E.closedIncidenceBinaryProperComparison h l D 2) :
    (forget₂ M AddCommGrpCat.{0}).obj ((Φ).obj (L)) ≅ (forget₂ M AddCommGrpCat.{0}).obj (ModuleCat.of (Λ) (Λ)) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : Finite (Λ) := finite_level k a
  exact E.closedIncidenceOriginal_topOfBinary h l D (ψ) a (regularAnnihilator a) s
    (binaryProper_topBound (Alg k) (R) proper)

/-- The original global derived image at every regular precision is
concentrated in degree two under only the off-degree mod-two comparisons. -/
@[no_expose] def closedIncidenceOriginal_regularConcentration
    (proper : ∀ d : ℕ, d+1 ≠ 2 → E.closedIncidenceBinaryProperComparison h l D (d+1)) :
    (chartCompactImage (V) (Λ)).obj (F) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B).smallEtaleTopology M) 2).obj (L) := by
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : Finite (Λ) := finite_level k a
  exact E.closedIncidenceOriginal_concentratedOfBinary h l D (ψ) a (regularAnnihilator a)
    (fun d hd ↦ binaryProper_offBound (Alg k) (R) d hd (proper d hd))

end DimensionGrowth.Endpoint
