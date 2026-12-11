/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiEquationReduction
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Both integral coefficient diagrams on a geometric equation scheme are
pullbacks of diagrams on the same equations over their field of definition. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory Algebra.TensorProduct
open scoped TensorProduct Classical
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EndpointOrthogonality EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m : ℕ}
variable (L : Type) [Field L] [Algebra k L] [Algebra L (Alg k)] [IsScalarTower k L (Alg k)]
variable (E : Finset (Poly L m))
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "F" => E.image (MvPolynomial.map (algebraMap L Ω))
local notation "g" => equationRingBaseChange E (F) rfl
local notation "A" => equationRing E
local notation "B" => equationRing (F)

/-- The scalar-extension morphism on the displayed quotients. -/
@[no_expose] def equationDescentMap : (A) →+* (B) :=
  (g).toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight : (A) →ₐ[L] Ω ⊗[L] (A)).toRingHom

omit [Fintype k] [Algebra k L] [IsScalarTower k L (Alg k)] in
theorem equationDescentMap_coordinate (i : Fin m) :
    equationDescentMap (k := k) L E (rawCoordinate E i) = rawCoordinate (F) i :=
  equationRingBaseChange_coordinate E (F) rfl i

omit [Fintype k] [Algebra k L] [IsScalarTower k L (Alg k)] in
/-- The map also preserves scalars of the full finite field of definition. -/
theorem equationDescentMap_base (x : L) :
    equationDescentMap (k := k) L E (algebraMap L (A) x) = algebraMap Ω (B) (algebraMap L Ω x) := by
  have h := equationRingBaseChange_mk E (F) rfl (MvPolynomial.C x)
  rw [MvPolynomial.map_C] at h
  exact h

omit [Fintype k] in
theorem equationDescentMap_scalar (x : k) :
    equationDescentMap (k := k) L E (algebraMap L (A) (algebraMap k L x)) = algebraMap Ω (B) (algebraMap k Ω x) := by
  have h := equationRingBaseChange_mk E (F) rfl (MvPolynomial.C (algebraMap k L x))
  rw [MvPolynomial.map_C] at h
  exact h.trans (congrArg (algebraMap Ω (B)) (IsScalarTower.algebraMap_apply k L Ω x).symm)

private theorem isUnit_one_tmul {l K R : Type} [Field l] [Field K] [Algebra l K]
    [CommRing R] [Algebra l R] (x : R) : IsUnit (1 ⊗ₜ[l] x : K ⊗[l] R) ↔ IsUnit x := by
  let swap := (Algebra.TensorProduct.comm l K R).toRingEquiv
  calc
    IsUnit (1 ⊗ₜ[l] x : K ⊗[l] R) ↔ IsUnit (swap (1 ⊗ₜ[l] x)) := (MulEquiv.isUnit_map swap).symm
    _ ↔ IsUnit (algebraMap R (R ⊗[l] K) x) := Iff.rfl
    _ ↔ IsUnit x := isUnit_map_iff _ _

omit [Fintype k] [Algebra k L] [IsScalarTower k L (Alg k)] in
theorem equationDescentMap_isUnit (x : A) : IsUnit (equationDescentMap (k := k) L E x) ↔ IsUnit x := by
  change IsUnit ((g) (1 ⊗ₜ[L] x)) ↔ _
  rw [MulEquiv.isUnit_map]
  exact isUnit_one_tmul x

local notation "s" => Spec.map (CommRingCat.ofHom (equationDescentMap (k := k) L E))
local notation "pb" => arithmeticPullback (s) (ModuleCat.{0} (Λ))
local notation "sourceBase" => ((algebraMap L (A)).comp (algebraMap k L)).toAlgebra
local notation "targetBase" => ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
variable [Nontrivial (equationRing (E.image (MvPolynomial.map (algebraMap L (Alg k)))))]
variable [Nontrivial (equationRing E)]

/-- The original k-translation action and all precision maps descend. -/
@[no_expose] def descendedAdditiveTower (i : Fin m) :
    letI := sourceBase
    letI := targetBase
    fourierIntegralLevelDiagram (k := k) (rawCoordinate E i) ⋙ pb ≅
      fourierIntegralLevelDiagram (k := k) (rawCoordinate (F) i) := by
  letI := sourceBase
  letI := targetBase
  exact phaseCoordinatePullback (k := k) _ (equationDescentMap_scalar (k := k) L E) _ _ (equationDescentMap_coordinate (k := k) L E i)

/-- The quadratic sign twist also comes from the finite field model
whenever its geometric coordinate is invertible. -/
@[no_expose] def descendedSignedTower (i j : Fin m)
    (et : Algebra.Etale (A) (Cover (rawCoordinate E j))) (et' : Algebra.Etale (B) (Cover (rawCoordinate (F) j))) :
    letI := sourceBase
    letI := targetBase
    signedTower (k := k) (rawCoordinate E i) (rawCoordinate E j) et ⋙ pb ≅
      signedTower (k := k) (rawCoordinate (F) i) (rawCoordinate (F) j) et' := by
  letI := sourceBase
  letI := targetBase
  exact signedTower_baseChange (k := k) _ (equationDescentMap_scalar (k := k) L E) _ _ _ _
    (equationDescentMap_coordinate (k := k) L E i) (equationDescentMap_coordinate (k := k) L E j) et et'

end DimensionGrowth.BettiPhaseGraph
