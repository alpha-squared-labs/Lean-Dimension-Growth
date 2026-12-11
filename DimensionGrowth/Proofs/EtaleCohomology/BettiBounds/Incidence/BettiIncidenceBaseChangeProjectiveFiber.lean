/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjective

/-! Arbitrary specialization of the normalized universal projective
hyperplane gives the global closed hyperplane with those coefficients. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open MvPolynomial Stacks.ProjectiveCohomology

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (u : Fin (n+1) → R)

/-- The normalized closed hyperplane inclusion is a morphism over its
coefficient ring. -/
@[reassoc] theorem projectiveIncidence_over :
    projectiveIncidence u ≫ projModelToSpec R (n+1) = projModelToSpec R n := by
  have h : polyDegreeZeroHom R (n+1) ≫ CommRingCat.ofHom (projectiveIncidenceGraded u).gradedZeroRingHom =
      polyDegreeZeroHom R n := by
    refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
    change aeval (R := R) (Fin.cons (linearIntercept u) X) (C r) = C r
    exact aeval_C _ _
  rw [projectiveIncidence, projModelToSpec_eq, projModelToSpec_eq, ← Category.assoc,
    Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp, h]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- Changing the coefficient ring in the global incidence is compatible
with the projective-space base change morphism. -/
theorem projectiveIncidence_naturality (φ : R →+* S) :
    projectiveIncidence (φ ∘ u) ≫ projModelMap (n+1) φ = projModelMap n φ ≫ projectiveIncidence u := by
  have h : (projectiveIncidenceGraded (φ ∘ u)).comp (polyGradedMap (Fin (n+2)) φ) =
      (polyGradedMap (Fin (n+1)) φ).comp (projectiveIncidenceGraded u) := by
    apply GradedRingHom.ext
    have e : (projectiveIncidenceGraded (φ ∘ u)).toRingHom.comp (MvPolynomial.map φ) =
        (MvPolynomial.map φ).comp (projectiveIncidenceGraded u).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [projectiveIncidenceGraded]
      · intro a
        cases a using Fin.cases <;> simp [projectiveIncidenceGraded, linearIntercept]
    intro p
    exact DFunLike.congr_fun e p
  unfold projectiveIncidence projModelMap
  simp only [← Proj.map_comp]
  congr 1

/-- For every coefficient homomorphism the global hyperplane with mapped
coefficients is the cartesian pullback of the original one. In particular
this identifies the universal family's closed and generic fibers with the
hyperplanes defined by the specialized linear forms. -/
theorem projectiveIncidence_isPullback (φ : R →+* S) :
    IsPullback (projectiveIncidence (φ ∘ u)) (projModelMap n φ)
      (projModelMap (n+1) φ) (projectiveIncidence u) := by
  apply IsPullback.of_right _ (projectiveIncidence_naturality u φ)
    (isPullback_projModelToSpec R S (n+1) φ)
  rw [projectiveIncidence_over, projectiveIncidence_over]
  exact (isPullback_projModelToSpec R S n φ)

/-- Specialization of the universal coefficient variables to a vector over
a field or ring recovers the actual closed hyperplane over that ring. -/
theorem projectiveUniversalIncidence_isPullback (k : Type) [CommRing k] [Algebra k R] :
    IsPullback (projectiveIncidence u) (projModelMap n (aeval u).toRingHom)
      (projModelMap (n+1) (aeval u).toRingHom) (projectiveIncidence (X : Fin (n+1) → MvPolynomial (Fin (n+1)) k)) := by
  simpa [Function.comp_def] using projectiveIncidence_isPullback
    (X : Fin (n+1) → MvPolynomial (Fin (n+1)) k) (aeval u).toRingHom

end DimensionGrowth.BettiIncidenceBaseChange
