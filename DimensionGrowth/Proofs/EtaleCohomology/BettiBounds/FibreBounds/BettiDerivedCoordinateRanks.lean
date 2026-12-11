/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateBound
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram

/-! Calculate the two coordinate ranks on the geometric equation scheme using
Stacks compact cohomology over the common character order. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct Classical
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Fχ" => ↥(characterCoefficientField ι ψ)
local instance {R : Type} [CommRing R] : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} R) :=
  (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R := R)).has_limits_of_shape ℕᵒᵖ

variable {F : Type} [Field F] {X : Scheme.{0}} {f : X ⟶ Spec (.of F)}
    (C : TauCeti.Compactification f) (d : ℕ)

/-- Each fixed-order small coefficient diagram gives an absolute derived
compact group diagram, with the original morphisms of the diagram. -/
@[no_expose] def derivedCompactOrderDiagram (R : Type) [CommRing R] (T : ℕᵒᵖ ⥤ ModSheaf X R) :
    ℕᵒᵖ ⥤ ModuleCat.{1} R :=
  T ⋙ EndpointOrthogonality.liftedSingle R X ⋙ compactlySupportedCohomologyGroup.{0,0} F f (EndpointOrthogonality.stacksCompactification C) R (d : ℤ)

@[no_expose] def derivedCompactOrderLimitIso (R : Type) [CommRing R] (T : ℕᵒᵖ ⥤ ModSheaf X R) :
    (ModuleCat.uliftFunctor.{1,0} R).obj (limit (T ⋙ fourierCompactModuleFunctor C.j R d)) ≅
      limit (derivedCompactOrderDiagram C d R T) := by
  let L := ModuleCat.uliftFunctor.{1,0} R
  let D := T ⋙ fourierCompactModuleFunctor C.j R d
  let e : D ⋙ L ≅ derivedCompactOrderDiagram C d R T := Functor.associator T _ L ≪≫
    Functor.isoWhiskerLeft T (EndpointOrthogonality.compactModuleComparison R F f (EndpointOrthogonality.stacksCompactification C) d)
  exact preservesLimitIso L D ≪≫ lim.mapIso e

variable (T : ℕᵒᵖ ⥤ ModSheaf X ↥(characterOrder ι ψ))

/-- Take the limit of the absolute derived compact groups, then tensor with
the finite two-adic field of the chosen character. -/
@[no_expose] def derivedOrderSystemRank :=
  Module.finrank (Fχ) ((ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)).obj
    (limit (derivedCompactOrderDiagram C d (O) T)))

/-- The coefficient-universe comparison respects all reduction maps, so
specialization after the limit gives the original project rank. -/
theorem orderSystemRank_eq_derived :
    orderSystemRank ι ψ C.j d T = derivedOrderSystemRank ι ψ C d T := by
  let D := T ⋙ fourierCompactModuleFunctor C.j (O) d
  let G := derivedCompactOrderDiagram C d (O) T
  let b : ↑(limit D) ≃ₗ[O] ↑(limit G) :=
    ULift.moduleEquiv.symm.trans (derivedCompactOrderLimitIso C d (O) T).toLinearEquiv
  exact (b.baseChange (O) (Fχ) _ _).finrank_eq

section EquationModel
open KummerSign MvPolynomial

local notation "Ω" => Alg k
local notation "geom" E:arg L:arg => Finset.image (MvPolynomial.map (algebraMap L Ω)) E
variable {m : ℕ} (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)]
    [IsScalarTower k L (Alg k)] (E : Finset (Poly L m)) (H : ℕ)

/-- The original boundedness condition expressed with absolute derived
compact groups of the two actual coefficient diagrams on the geometric fibre. -/
def DerivedFiniteModelCoordinateBound : Prop :=
  ∀ [Nontrivial (equationRing E)],
    letI := ((algebraMap L (equationRing E)).comp (algebraMap k L)).toAlgebra
    letI := compositeAlgebra_tower (K := k) (L := L) (B := equationRing E)
    let f := Spec.map (CommRingCat.ofHom (equationDescentMap (k := k) L E))
    let pb := arithmeticPullback f (ModuleCat.{0} (O))
    ∀ (C : TauCeti.Compactification (Spec.algebraMap Ω (equationRing (geom E L)))) (i : Fin m) (ds : Finset ℕ),
      let T := orderTraceDiagram ι ψ L (rawCoordinate E i)
      (∑ d ∈ ds, derivedOrderSystemRank ι ψ C d (T ⋙ pb)) ≤ H ∧
      ∀ (j : Fin m), IsUnit (rawCoordinate E j) → ∀ et : Algebra.Etale _ (Cover (rawCoordinate E j)),
        let signed := T ⋙ tensorCoefficientRight (signSheaf (rawCoordinate E j) et (O))
        (∑ d ∈ ds, derivedOrderSystemRank ι ψ C d (signed ⋙ pb)) ≤ H

theorem finiteModelCoordinateBound_iff_derived :
    FiniteModelCoordinateBound L E H ι ψ ↔ DerivedFiniteModelCoordinateBound ι ψ L E H := by
  simp only [FiniteModelCoordinateBound, DerivedFiniteModelCoordinateBound, ← orderSystemRank_eq_derived]

end EquationModel
end DimensionGrowth.BettiPhaseGraph

namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

/-- Uniform bounds for the absolute derived compact groups on the two
geometric coefficient diagrams suffice for the shared Betti estimate. -/
theorem uniformBetti_of_derivedCoordinateBounds (seed : EtaleData) (ι : Coeff →+* ℂ)
    (bound : ∀ m r e : ℕ, ∃ H p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
      p₀ < ringChar k → ringChar k ≠ 2 → ψ ≠ 1 →
      ∀ (L : IntermediateField k (Alg k)) [FiniteDimensional k L] [Fintype L],
        extendChar (E := L) ψ ≠ 1 → quadraticChar L ≠ 1 →
        ∀ E : Finset (Poly L m), E.card ≤ r → (∀ p ∈ E, p.totalDegree ≤ e) →
          DerivedFiniteModelCoordinateBound ι ψ L E H) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  apply uniformBetti_of_finiteEquationCoordinateBounds
  intro m r e
  obtain ⟨H,p₀,h⟩ := bound m r e
  refine ⟨H,p₀,?_⟩
  intro k _ _ ψ hp odd nt L _ _ ntr quad E card deg
  exact (finiteModelCoordinateBound_iff_derived ι ψ L E H).mpr (h k ψ hp odd nt L ntr quad E card deg)

end DimensionGrowth
