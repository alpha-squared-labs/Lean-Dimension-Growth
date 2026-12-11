/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryIdeal
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueEvaluation
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalPoints

/-! Rational tuples in the residual open and its entire closed complement.
The equations and the original phase coordinates work over every extension
with a fixed presentation in the algebraic closure. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry Topology
namespace DimensionGrowth.Deligne
open FourierConstructibleCurve
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 75000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "F₀" => ↥(parameterResidueField t)
local notation "S" => A.domain t
local notation "V" => vanishingIdeal Ω (S)
local notation "I" => residueClosureIdeal A t
local notation "J" => residueBoundaryIdeal A t
local notation "φ" => MvPolynomial.map (σ := Fin n) (algebraMap F₀ Ω)
local notation "π" => Ideal.Quotient.mk (V)
variable {L : Type} [Field L] [Algebra (parameterResidueField t) L]

omit [Fintype k] in
theorem residueEquations_pointTest (j : L →ₐ[F₀] Ω) (x : Vec L n) (B : Ideal (Poly F₀ n)) :
    (∀ f ∈ B, aeval x f = 0) ↔ extendVec j.toRingHom x ∈ zeroLocus Ω (B.map (φ)) := by
  let y := extendVec j.toRingHom x
  change _ ↔ B.map (φ) ≤ RingHom.ker (eval y)
  rw [Ideal.map_le_iff_le_comap]
  constructor
  · intro h f hf
    change eval y ((φ) f) = 0
    rw [residuePolynomial_eval t j x f,h f hf,map_zero]
  · intro h f hf
    apply j.injective
    rw [map_zero]
    exact (residuePolynomial_eval t j x f).symm.trans (h hf)

theorem residueBoundary_openPointTest (desc : A.definedOver)
    {v : Vec Ω n → Ω} (M : ConstructiblePhaseModel (k := k) (S) v) (op : IsOpen M.locus)
    (j : L →ₐ[F₀] Ω) (x : Vec L n) :
    ((∀ f ∈ (I), aeval x f = 0) ∧ ¬ ∀ f ∈ (J), aeval x f = 0) ↔
      extendVec j.toRingHom x ∈ (S) := by
  let y := extendVec j.toRingHom x
  have clo := residueEquations_pointTest t j x (I)
  rw [residueClosureIdeal_map A t desc] at clo
  have bd := residueEquations_pointTest t j x (J)
  rw [residueBoundaryIdeal_map A t desc] at bd
  rw [clo,bd]
  have cut (z : zeroLocus Ω (V)) : z.val ∈ (S) ↔ z.val ∉ zeroLocus Ω (vanishingIdeal Ω (geometricBoundary (S))) := by
    rw [← M.membership z]
    have h : affinePoint (S) z ∈ M.locus ↔ affinePoint (S) z ∈ M.interiorOpen := by
      change _ ↔ _ ∈ interior M.locus
      rw [op.interior_eq]
    rw [h,actualInterior_eq_boundaryExterior M]
    change (¬ (vanishingIdeal Ω (geometricBoundary (S))).map (π) ≤ (affinePoint (S) z).asIdeal) ↔ _
    rw [Ideal.map_le_iff_le_comap]
    rfl
  constructor
  · intro ⟨hc,hb⟩
    exact (cut ⟨y,hc⟩).mpr hb
  · intro hs
    have hc : y ∈ zeroLocus Ω (V) := zeroLocus_vanishingIdeal_le _ hs
    exact ⟨hc,(cut ⟨y,hc⟩).mp hs⟩

abbrev boundaryPointsAwayAlgebra {F : Type} [Field F] {d : ℕ} (B : Ideal (Poly F d)) (g : Poly F d) :
    Algebra F (Localization.Away (Ideal.Quotient.mk B g)) := inferInstance
local instance (Q : Poly F₀ n) : Algebra F₀ (residuePrincipalRing A t Q) := boundaryPointsAwayAlgebra (I) Q

/-- A point on the ambient unit chart is outside the original locally
closed fibre exactly when all descended boundary equations vanish. -/
theorem residueBoundary_closedPointTest (desc : A.definedOver)
    {v : Vec Ω n → Ω} (M : ConstructiblePhaseModel (k := k) (S) v) (op : IsOpen M.locus)
    (j : L →ₐ[F₀] Ω) (Q : Poly F₀ n) (a : residuePrincipalRing A t Q →ₐ[F₀] L) :
    (∀ f ∈ (J), a (principalPolynomialClass (I) Q f) = 0) ↔
      extendVec j.toRingHom ((principalPolynomialPointsEquiv (I) Q a).val) ∉ (S) := by
  classical
  let z := principalPolynomialPointsEquiv (I) Q a
  have h := residueBoundary_openPointTest A t desc M op j z.val
  rw [and_iff_right z.property.1] at h
  simp_rw [principalPolynomialPointsEquiv_eval]
  exact not_not.symm.trans (not_congr h)

end DimensionGrowth.Deligne
