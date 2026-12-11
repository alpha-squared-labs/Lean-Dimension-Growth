/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionIncidenceCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedCoordinateBaseChange

/-! The actual affine hyperplane substitution on the principal open of the
marked coordinate. Scalar extension commutes with the localized substitution. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open BettiIncidenceBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [Field R] {d : ℕ} (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j})
    (e : Fin (d+1) ≃ Option (Fin d)) (u : Fin (d+1) → R) (v : Fin (d+1)) (w : Fin d) (mark : e v = some w)
local notation "A" T:arg z:arg => signedCoordinateRing T z
local notation "loc" T:arg z:arg => algebraMap (Poly T _) (A T z)
local notation "φ" => sectionAffineMap j a e u

include mark

theorem sectionAffineMap_mark : (φ) (X v) = X w := by simp [sectionAffineMap,mark]

/-- The section morphism on the marks is induced by localization at the
original variable, which maps to the actual variable on the section. -/
def markedSectionMap : (A R v) →ₐ[R] (A R w) :=
  IsLocalization.Away.liftAlgHom (S:=A R v) (X v)
    (f:=(IsScalarTower.toAlgHom R (Poly R d) (A R w)).comp (φ)) (by
      change IsUnit ((loc R w) ((φ) (X v)))
      rw [sectionAffineMap_mark j a e u v w mark]
      exact IsLocalization.Away.algebraMap_isUnit (S:=A R w) (X w))

theorem markedSectionMap_polynomial (P : Poly R (d+1)) :
    markedSectionMap j a e u v w mark ((loc R v) P) = (loc R w) ((φ) P) := by
  unfold markedSectionMap
  rw [IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  rfl

theorem markedSectionMap_mark :
    markedSectionMap j a e u v w mark ((loc R v) (X v)) = (loc R w) (X w) := by
  rw [markedSectionMap_polynomial,sectionAffineMap_mark j a e u v w mark]

/-- The localized section is exactly the pullback of the principal open
of the ambient mark to the polynomial hyperplane section. -/
theorem markedSectionMap_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (markedSectionMap j a e u v w mark).toRingHom))
      (Spec.algebraMap (Poly R d) (A R w)) (Spec.algebraMap (Poly R (d+1)) (A R v))
      (Spec.map (CommRingCat.ofHom (φ).toRingHom)) := by
  have : IsLocalization ((Submonoid.powers (X v : Poly R (d+1))).map (φ).toRingHom) (A R w) := by
    rw [Submonoid.map_powers,show (φ).toRingHom (X v) = X w from sectionAffineMap_mark j a e u v w mark]
    infer_instance
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization (φ).toRingHom
    (markedSectionMap j a e u v w mark).toRingHom (RingHom.ext (markedSectionMap_polynomial j a e u v w mark))
    (Submonoid.powers (X v)))).flip

/-- The same localized morphism on the geometric chart is obtained by
extending the coefficients of the chosen finite-field section. -/
theorem markedSectionMap_changeCoefficients (T : Type) [Field T] [Algebra R T] :
    (signedCoordinateChange R T w).toRingHom.comp (markedSectionMap j a e u v w mark).toRingHom =
      (markedSectionMap j a e (algebraMap R T ∘ u) v w mark).toRingHom.comp (signedCoordinateChange R T v).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X v : Poly R (d+1)))
  apply RingHom.ext
  intro P
  change signedCoordinateChange R T w (markedSectionMap j a e u v w mark ((loc R v) P)) =
    markedSectionMap j a e _ v w mark (signedCoordinateChange R T v ((loc R v) P))
  rw [markedSectionMap_polynomial,signedCoordinateChange_polynomial,signedCoordinateChange_polynomial,markedSectionMap_polynomial]
  exact congrArg (loc T w) (sectionAffineMap_changeCoefficients j a e u (algebraMap R T) P)

end DimensionGrowth.BettiPhaseGraph
