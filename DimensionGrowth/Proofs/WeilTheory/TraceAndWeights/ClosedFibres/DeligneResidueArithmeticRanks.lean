/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueStacksCompactRanks
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRealization
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions

/-! The dimensions of the actual arithmetic compact groups for the two
residue-field coefficient towers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier FourierConstructibleCurve
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
    {v u : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) (A.domain t) v)
    (U : ConstructiblePhaseModel (k := k) (A.domain t) u)
local notation "Ω" => Alg k
local notation "F₀" => ↥(parameterResidueField t)
local notation "I₀" => residueClosureIdeal A t
local notation "I₁" => vanishingIdeal Ω (A.domain t)
local notation "Q₀" => Poly (F₀) n ⧸ I₀
local notation "Q₁" => fourierComponentRing (A.domain t)
local notation "π₀" => Ideal.Quotient.mk (I₀)
local notation "φ" => residueClosureRingMap A t
local notation "Λ" => Integral k
local notation "Hc" f:arg J:arg d:arg => compactSupportSheafCohomology (Λ) f J Ω (d : ℤ)
local notation "lift" R:arg => sheafCompose (Spec (.of R)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
local instance : Algebra (F₀) (Q₀) := coordinateQuotientAlgebra (I₀)
local instance : Algebra Ω (Q₁) := coordinateQuotientAlgebra (I₁)

theorem residueAdditiveArithmeticRank (desc : A.definedOver) {b : ℕ} (cx : complexity (A.domain t) b)
    (P : Poly (F₀) n) (eqP : (φ) ((π₀) P) = M.phase) (odd : ringChar k ≠ 2)
    (J : CompactificationOf (Over.mk (Spec.algebraMap (F₀) (Q₀))))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Module.finrank Coeff ((stacksCharacterLimit ι ψ).obj
      ((residueAdditiveDiagram A t M P ⋙ lift (Q₀)) ⋙ Hc (Spec.algebraMap (F₀) (Q₀)) J i)) =
      Module.finrank Coeff (M.compactModule odd ι ψ i) := by
  let := finiteTypeSpecNoetherian Ω (Q₁)
  let e := residueClosureScalarEquiv A t desc
  let C := compactificationOfScalarEquiv e J
  have sq := compactOpenOfScalarEquiv_square e J
  rw [residueClosureScalarEquiv_map] at sq
  exact (stacksDescendedCompactTower_finrank _ J (φ) C.j sq _ i ι ψ).trans
    (residueAdditiveCompactModelOn A t M desc cx P eqP odd C ι ψ i).some.toLinearEquiv.finrank_eq.symm

variable (P Q : Poly (parameterResidueField t) n)
local notation "q₀" => Ideal.Quotient.mk (I₀) Q
local notation "B₀" => Localization.Away (q₀)
local instance : Algebra (F₀) (B₀) := coordinateUnitAlgebra (I₀) Q

theorem residueSignedArithmeticRank (desc : A.definedOver) {b : ℕ} (cx : complexity (A.domain t) b)
    (eqP : (φ) ((π₀) P) = M.phase) (eqQ : (φ) ((π₀) Q) = U.phase)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain t, u x ≠ 0)
    (J : CompactificationOf (Over.mk (Spec.algebraMap (F₀) (B₀))))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    Module.finrank Coeff ((stacksCharacterLimit ι ψ).obj
      ((residueSignedDiagram A t U P Q eqQ odd nz ⋙ lift (B₀)) ⋙ Hc (Spec.algebraMap (F₀) (B₀)) J i)) =
      Module.finrank Coeff (M.signCompactModule U nz odd ι ψ i) := by
  let := finiteTypeSpecNoetherian Ω U.unitChart
  let e := residualUnitScalarEquiv A t desc U Q eqQ
  let C := compactificationOfScalarEquiv e J
  have sq := compactOpenOfScalarEquiv_square e J
  rw [residualUnitScalarEquiv_map] at sq
  exact (stacksDescendedCompactTower_finrank _ J (residualUnitMap A t U Q eqQ) C.j sq _ i ι ψ).trans
    (residueSignedCompactModelOn A t M U P Q desc cx eqP eqQ odd nz C ι ψ i).some.toLinearEquiv.finrank_eq.symm

/-- In dimension at most one the omitted closed points form a finite set.
Thus the open-curve definition of the shared rank also computes the
original compact group on every constructible polynomial support. -/
theorem constructibleGeometricAdditiveRank (seed : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (M : ConstructiblePhaseModel (k := k) (A.domain t) (A.value t))
    (cx : ∃ b, complexity (A.domain t) b) (odd : ringChar k ≠ 2)
    (one : ∀ x ∈ A.domain t, A.unit t x = 1) (i : ℕ) :
    (seed.withGeometricRanks ι).rank A ψ t i = Module.finrank Coeff (M.compactModule odd ι ψ i) := by
  by_cases low : affineDim (A.domain t) ≤ 1
  · let O := domainOpen (A.domain t) cx low
    have op : IsOpen M.locus := by
      rw [M.locus_eq_open_of_points O (fun z ↦ (affinePoint_mem (A.domain t) cx low z).symm)]
      exact O.isOpen
    let C := fourierConstructibleCompactification (I₁) M.interiorOpen
    obtain ⟨a,b⟩ := M.geometricOpenModels_agree op EndpointOrthogonality.properCurveBaseChange C odd ι ψ i
    rw [geometricRanks_low seed ι A ψ t i low,geometricOpenRanks_eq seed ι A ψ t i one (M.toOpenPhaseModel op)]
    exact (a.some ≪≫ b.some.symm).toLinearEquiv.finrank_eq
  · exact geometricRanks_constructible seed ι A ψ t i odd (lt_of_not_ge low) one M

variable (V : ConstructiblePhaseModel (k := k) (A.domain t) (A.value t))
    (W : ConstructiblePhaseModel (k := k) (A.domain t) (A.unit t))

/-- The phase representatives, the arithmetic support and its coefficient
diagram are chosen once, before the compactification, embedding,
additive character and degree. Both cases give the shared geometric rank. -/
theorem residuePolynomialArithmeticRanks (desc : A.definedOver) {b : ℕ} (cx : complexity (A.domain t) b)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ A.domain t, A.unit t x ≠ 0) :
    ∃ (P Q : Poly (F₀) n) (eqQ : (φ) ((π₀) Q) = W.phase),
    (φ) ((π₀) P) = V.phase ∧
    ((∀ x ∈ A.domain t, A.unit t x = 1) →
      ∀ (J : CompactificationOf (Over.mk (Spec.algebraMap (F₀) (Q₀)))) (seed : EtaleData)
        (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ),
      Module.finrank Coeff ((stacksCharacterLimit ι ψ).obj
        ((residueAdditiveDiagram A t V P ⋙ lift (Q₀)) ⋙ Hc (Spec.algebraMap (F₀) (Q₀)) J i)) =
          (seed.withGeometricRanks ι).rank A ψ t i) ∧
    ((¬ ∀ x ∈ A.domain t, A.unit t x = 1) →
      let B := Localization.Away ((π₀) Q)
      letI : Algebra (F₀) B := coordinateUnitAlgebra (I₀) Q
      ∀ (J : CompactificationOf (Over.mk (Spec.algebraMap (F₀) B))) (seed : EtaleData)
        (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ),
      Module.finrank Coeff ((stacksCharacterLimit ι ψ).obj
        ((residueSignedDiagram A t W P Q eqQ odd nz ⋙ lift B) ⋙ Hc (Spec.algebraMap (F₀) B) J i)) =
          (seed.withGeometricRanks ι).rank A ψ t i) := by
  obtain ⟨P,Q,hP,hQ⟩ := residueModel_parameters A t desc V W
  have eqP := (residueClosureRingMap_class A t P).trans hP
  have eqQ := (residueClosureRingMap_class A t Q).trans hQ
  refine ⟨P,Q,eqQ,eqP,?_,?_⟩
  · intro one J seed ι ψ i
    exact (residueAdditiveArithmeticRank A t V desc cx P eqP odd J ι ψ i).trans
      (constructibleGeometricAdditiveRank A t seed ι ψ V ⟨b,cx⟩ odd one i).symm
  · intro varies
    dsimp only
    intro J seed ι ψ i
    exact (residueSignedArithmeticRank A t V W P Q desc cx eqP eqQ odd nz J ι ψ i).trans
      (geometricRanks_kummer seed ι A ψ t i V W nz odd varies).symm

end DimensionGrowth.Deligne
