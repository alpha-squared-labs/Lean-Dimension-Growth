/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneResidualUnitChart
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalRanks

import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions

/-! The arithmetic signed coefficient on the residual unit chart pulls
back to the original two-adic diagram used for the geometric rank. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Deligne
open EtaleCompactSections FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "kₜ" => parameterResidueField t
local notation "S" => A.domain t
local notation "I₀" => residueClosureIdeal A t
local notation "Q₀" => Poly (kₜ) n ⧸ I₀
local notation "Q₁" => fourierComponentRing (S)
local notation "groundClass" => Ideal.Quotient.mk (I₀)
local notation "φ" => residueClosureRingMap A t
variable {v u : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) (A.domain t) v) (U : ConstructiblePhaseModel (k := k) (A.domain t) u)
variable (P Q : Poly (parameterResidueField t) n) (eqP : residueClosureRingMap A t (Ideal.Quotient.mk (residueClosureIdeal A t) P) = M.phase) (eqQ : residueClosureRingMap A t (Ideal.Quotient.mk (residueClosureIdeal A t) Q) = U.phase)
local notation "q₀" => (groundClass) Q
local notation "B₀" => Localization.Away (q₀)
local notation "B₁" => U.unitChart
local notation "loc₀" => @algebraMap (Q₀) (B₀) (Ideal.Quotient.commSemiring (I₀)) inferInstance inferInstance
local notation "loc₁" => algebraMap (Q₁) (B₁)
local notation "liftQ" => residualUnitMap A t U Q eqQ
local notation "Λ" => Integral k

/-- The arithmetic sign and additive phase with a single uniform support
cut at all precisions. The term is natural in the dyadic transition maps. -/
@[no_expose] def residueSignedCoefficientTower (desc : A.definedOver) {b : ℕ} (cx : complexity (S) b)
    (odd : ringChar k ≠ 2) (nz : ∀ x ∈ (S), u x ≠ 0)
    (e₀ : Algebra.Etale (B₀) (Cover ((loc₀) (q₀)))) :
    letI := U.unitChart_nontrivial nz
    letI : Nontrivial (B₀) := (liftQ).domain_nontrivial
    letI := ((algebraMap Ω (B₁)).comp (algebraMap k Ω)).toAlgebra
    letI := ((loc₀).comp ((quotientPolynomialCoefficients (F := (kₜ)) (d := n) (I₀)).comp (algebraMap k (kₜ)))).toAlgebra
    signedTower (k := k) ((loc₀) ((groundClass) P)) ((loc₀) (q₀)) e₀ ⋙
      residualUnitCut A t Q (Λ) ⋙ arithmeticPullback (Spec.map (CommRingCat.ofHom (liftQ))) (ModuleCat.{0} (Λ)) ≅
      signedTower (k := k) ((loc₁) M.phase) ((loc₁) U.phase) (U.unitChartEtale odd nz) ⋙ U.unitChartCut := by
  letI := U.unitChart_nontrivial nz
  letI : Nontrivial (B₀) := (liftQ).domain_nontrivial
  letI := ((algebraMap Ω (B₁)).comp (algebraMap k Ω)).toAlgebra
  letI := ((loc₀).comp ((quotientPolynomialCoefficients (F := (kₜ)) (d := n) (I₀)).comp (algebraMap k (kₜ)))).toAlgebra
  haveI : IsNoetherian (Spec (.of (B₁))) := finiteTypeSpecNoetherian Ω (B₁)
  have base (c : k) : (liftQ) (algebraMap k (B₀) c) = algebraMap k (B₁) c := by
    change (liftQ) ((loc₀) ((groundClass) (C (algebraMap k (kₜ) c)))) =
      (loc₁) (Ideal.Quotient.mk (vanishingIdeal Ω (S)) (C (algebraMap k Ω c)))
    rw [residualUnitMap_class,residueClosureRingMap_class,MvPolynomial.map_C]
    rfl
  let D := signedTower (k := k) ((loc₀) ((groundClass) P)) ((loc₀) (q₀)) e₀
  let e := signedTower_baseChange (k := k) (liftQ) base _ _ _ _
    ((residualUnitMap_class A t U Q eqQ _).trans (congrArg (loc₁) eqP))
    ((residualUnitMap_class A t U Q eqQ _).trans (congrArg (loc₁) eqQ)) e₀ (U.unitChartEtale odd nz)
  exact Functor.isoWhiskerLeft D (residualUnitCutComparison A t U Q eqQ desc cx) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e U.unitChartCut

end DimensionGrowth.Deligne
