/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueSupportCut
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPhaseCoordinatePullback
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueSupportCut

/-! Descent of the actual bounded additive coefficient tower, with the
support cut and the maps between dyadic precisions, to the parameter field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Deligne
open FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "kₜ" => parameterResidueField t
local notation "S" => A.domain t
local notation "geomIdeal" => vanishingIdeal Ω (S)
local notation "groundIdeal" => residueClosureIdeal A t
local notation "Q₀" => Poly (kₜ) n ⧸ groundIdeal
local notation "Q₁" => fourierComponentRing (S)
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap (kₜ) Ω)
local notation "Λ" => Integral k
local notation "MΛ" => ModuleCat.{0} (Λ)

def quotientPolynomialCoefficients {F : Type} [Field F] {d : ℕ} (J : Ideal (Poly F d)) : F →+* Poly F d ⧸ J :=
  (Ideal.Quotient.mk J).comp (MvPolynomial.C : F →+* Poly F d)

/-- Extension of the arithmetic coordinate ring inside the geometric
reduced closure. -/
def residueClosureRingMap : (Q₀) →+* (Q₁) := Ideal.quotientMap (geomIdeal) (φ) (by
  change (groundIdeal) ≤ (geomIdeal).comap (φ)
  unfold residueClosureIdeal
  exact le_rfl)

omit [Fintype k] in
theorem residueClosureRingMap_class (P : Poly (kₜ) n) :
    residueClosureRingMap A t (Ideal.Quotient.mk (groundIdeal) P) = Ideal.Quotient.mk (geomIdeal) ((φ) P) := rfl

/-- Pulling back a tower cut by an arithmetic selector commutes with both
the selector and the coefficient tower, including the transition maps. -/
def cutCoefficientTowerIso {J C D : Type*} [Category* J] [Category* C] [Category* D]
    {T : J ⥤ C} {U : J ⥤ D} {F : C ⥤ D} {U₀ : C ⥤ C} {V : D ⥤ D}
    (tower : T ⋙ F ≅ U) (cut : U₀ ⋙ F ≅ F ⋙ V) : T ⋙ U₀ ⋙ F ≅ U ⋙ V :=
  Functor.isoWhiskerLeft T cut ≪≫ (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight tower V

/-- On each precision the phase is the original one. The diagram
isomorphism also intertwines every coefficient reduction after cutting. -/
@[no_expose] def residueAdditiveCoefficientTower (desc : A.definedOver) {b : ℕ} (cx : complexity (S) b)
    [nontrivGround : Nontrivial (Q₀)] [nontrivGeom : Nontrivial (Q₁)]
    [algGround : Algebra k (Q₀)] [algGeom : Algebra k (Q₁)] [IsNoetherian (Spec (.of (Q₁)))]
    {v : Vec Ω n → Ω} (M : ConstructiblePhaseModel (k := k) (S) v)
    (base : ∀ c : k, (residueClosureRingMap A t) (algebraMap k (Q₀) c) = algebraMap k (Q₁) c)
    (P : Poly (kₜ) n) (eq : Ideal.Quotient.mk (geomIdeal) ((φ) P) = M.phase) :=
  cutCoefficientTowerIso
    (@EndpointOrthogonality.phaseCoordinatePullback k (Q₀) (Q₁) _ _ _ nontrivGround algGround _ nontrivGeom algGeom _
      (residueClosureRingMap A t) base _ _ ((residueClosureRingMap_class A t P).trans eq))
    (residueClosureCutComparison A t desc cx M)

end DimensionGrowth.Deligne
