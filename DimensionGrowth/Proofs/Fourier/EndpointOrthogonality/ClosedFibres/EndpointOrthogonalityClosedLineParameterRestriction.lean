/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineNilShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleParameterHigherImage

/-! Restriction in the parameter of a compactified free affine coordinate,
including the pullback of a residual sheaf already on the parameter base. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K S A : Type) [CommRing K] [CommRing S] [CommRing A]
  [Algebra K S] [Algebra S A] [Algebra K A] [IsScalarTower K S A]
variable (T : TauCeti.Compactification (standardCompactLineProjection K))
local notation "g" L:arg F:arg => Spec.map (CommRingCat.ofHom (algebraMap L F))
local notation "a" L:arg F:arg => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap L F)))
local notation "W" L:arg => standardLineBaseCompactification K L T
local notation "p₁" L:arg => pullback.fst T.p (g K L)
local notation "p₂" L:arg => pullback.snd T.p (g K L)

private theorem parameter_comp : (g S A) ≫ (g K S) = (g K A) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K S A).symm)

private theorem affineParameter_comp : (a S A) ≫ (a K S) = (a K A) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (Polynomial.mapRingHom (algebraMap S A)).comp (Polynomial.mapRingHom (algebraMap K S)) = _
  rw [Polynomial.mapRingHom_comp, ← IsScalarTower.algebraMap_eq K S A]
  rfl

/-- The morphism of proper models under further scalar extension. -/
def closedLineParameterMap : (W A).Xbar ⟶ (W S).Xbar :=
  pullback.lift (p₁ A) ((p₂ A) ≫ (g S A)) (by rw [Category.assoc,parameter_comp,pullback.condition])
local notation "b" => closedLineParameterMap K S A T

/-- Both proper models are pulled back from the same compactification. -/
theorem closedLineParameterMap_cartesian : IsPullback (b) (W A).p (W S).p (g S A) := by
  have h := IsPullback.of_hasPullback T.p (g K A)
  have f : (b) ≫ (p₁ S) = (p₁ A) := pullback.lift_fst ..
  have hs : (b) ≫ (p₂ S) = (p₂ A) ≫ (g S A) := pullback.lift_snd ..
  apply IsPullback.of_right (h₁₂ := p₁ S) (h₂₂ := g K S) _ hs (IsPullback.of_hasPullback T.p (g K S))
  rw [f,parameter_comp]
  exact h

/-- The affine opens in the two proper models form a Cartesian square. -/
theorem closedLineParameterOpen_cartesian : IsPullback (a S A) (W A).j (W S).j (b) := by
  have os := standardLineOpenCartesian K S T
  have oa := standardLineOpenCartesian K A T
  have f : (b) ≫ (p₁ S) = (p₁ A) := pullback.lift_fst ..
  have snd : (b) ≫ (p₂ S) = (p₂ A) ≫ (g S A) := pullback.lift_snd ..
  have w : (a S A) ≫ (W S).j = (W A).j ≫ (b) := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,← os.w,f,← Category.assoc,affineParameter_comp,oa.w]
    · rw [Category.assoc,Category.assoc,snd,← Category.assoc (W A).j]
      change (a S A) ≫ (W S).j ≫ (W S).p = ((W A).j ≫ (W A).p) ≫ (g S A)
      rw [(W S).obj.ι_π,(W A).obj.ι_π]
      exact (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial S A).w
  apply IsPullback.of_right (h₁₂ := a K S) (h₂₂ := p₁ S) _ w os
  rw [affineParameter_comp,f]
  exact oa

variable (R : Type) [CommRing R] (G : Sheaf (Spec (.of S)).smallEtaleTopology (ModuleCat.{0} R))
local notation "M" => ModuleCat.{0} R
local notation "pb" v:arg => arithmeticPullback v M
local notation "π" L:arg => standardCompactLineProjection L
local notation "H" L:arg d:arg => chartCompactHigherImage (W L) R d

/-- The higher compact image of a pulled-back residual coefficient sheaf
commutes with further étale parameter restriction on these proper models. -/
def closedLineResidual_etaleRestriction [Etale (g S A)] (d : ℕ) :
    (pb (g S A)).obj (((H S d)).obj ((pb (π S)).obj G)) ≅
      ((H A d)).obj ((pb (π A)).obj ((pb (g S A)).obj G)) := by
  let h := (arithmeticPullbackSquare M (π S) (g S A) (a S A) (π A)
    (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial S A).w).app G
  let ext := (extensionByZeroArithmeticIso (closedLineParameterOpen_cartesian K S A T) R).app _ ≪≫
    (extensionByZero (W A).j R).mapIso h
  exact (etaleParameterHigherIso (closedLineParameterMap_cartesian K S A T).flip R d).app _ ≪≫
    ((EtaleBaseChange.push (W A).p R).rightDerived d).mapIso ext

end DimensionGrowth.EndpointOrthogonality
