/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckStalk

/-! The additive group action over the reciprocal base, with the frequency left variable. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard
variable {A : Type} [CommRing A] [IsDomain A] (p e : ℕ) [Fact p.Prime] [CharP A p] (hq : 2 ≤ p^e) (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "T" => InfinityVariableFiniteRing (p^e) ξ
local notation "r" => algebraMap A (R) ξ
local notation "y" => infinityOrdinaryFrequency A
local instance : IsDomain (InfinityFrequencyRing A) := Localization.Away.isDomain Polynomial.X_ne_zero
local instance : CharP (InfinityFrequencyRing A) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
  simpa only [map_natCast,map_zero] using congrArg (algebraMap A (R)) (CharP.cast_eq_zero A p))
variable (c : A) (hc : c^(p^e) = c)
include hc in
omit [IsDomain A] [Fact p.Prime] [CharP A p] in
private theorem scalarFrob : (algebraMap A (R) c)^(p^e) = algebraMap A (R) c := by rw [← map_pow,hc]
def infinityVariableDeck : Spec (.of (T)) ≅ Spec (.of (T)) :=
  Scheme.Spec.mapIso (infinityFiniteDeck p e hq (algebraMap A (R) c) (scalarFrob p e c hc) (r) (y)).toRingEquiv.toCommRingCatIso.op
local notation "d" => (infinityVariableDeck p e hq ξ c hc).hom
local notation "b" => Spec.algebraMap A (T)

/-- Translation fixes the reciprocal coordinate and the invertible frequency,
so acts over the target of the finite compactifying map. -/
theorem infinityVariableDeck_over_frequency : (d) ≫ Spec.algebraMap (R) (T) = Spec.algebraMap (R) (T) :=
  infinityDeck_over p e hq (r) (y) (algebraMap A (R) c) (scalarFrob p e c hc)

theorem infinityVariableDeck_over : (d) ≫ (b) = (b) := by
  have w := infinityVariableDeck_over_frequency p e hq ξ c hc
  have fac : Spec.algebraMap (R) (T) ≫ Spec.algebraMap A (R) = (b) := by
    rw [← Spec.map_comp]
    apply congrArg (fun f : A →+* (T) => Spec.map (CommRingCat.ofHom f))
    exact (IsScalarTower.algebraMap_eq A (R) (T)).symm
  change (d) ≫ Spec.algebraMap (R) (T) = _ at w
  rw [← fac,← Category.assoc,w]

end DimensionGrowth.Fourier
