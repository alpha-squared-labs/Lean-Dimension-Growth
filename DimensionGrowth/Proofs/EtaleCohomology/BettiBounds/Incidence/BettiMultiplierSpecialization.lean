/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiZeroMultiplier

/-! Restriction of the multiplier phase to the two actual schemes defined
by one of the equations: its principal open and its scheme-theoretic zero
locus. The formulas allow nilpotents in the parameter ring. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
variable {F S A : Type} [CommRing F] [CommRing S] [CommRing A] [Algebra F S] [Algebra F A]

theorem multiplierPhase_map (f : S →ₐ[F] A) (a b : S) :
    Spec.map (CommRingCat.ofHom (mapRingHom f.toRingHom)) ≫ multiplierPhaseMap (F := F) a b =
      multiplierPhaseMap (F := F) (f a) (f b) := by
  unfold multiplierPhaseMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext x <;> simp [CommRingCat.hom_comp]

/-- On the principal open of the equation, the restricted actual phase
is an affine-line coordinate over the parameter ring. -/
theorem multiplierPhase_principalOpen (a b : S) :
    IsPullback (Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap S (Localization.Away a)))) ≫
        multiplierPhaseMap (F := F) a b)
      (Spec.algebraMap (Localization.Away a) (Polynomial (Localization.Away a)))
      (Spec.algebraMap F F[X]) (Spec.algebraMap F (Localization.Away a)) := by
  let f := IsScalarTower.toAlgHom F S (Localization.Away a)
  rw [show Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap S (Localization.Away a)))) ≫
      multiplierPhaseMap (F := F) a b = _ from multiplierPhase_map f a b]
  exact multiplierPhase_cartesian _ _ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a)

/-- On the full closed subscheme, restriction of the phase factors through
the remaining constant term on the base. -/
theorem multiplierPhase_quotient (I : Ideal S) (a b : S) (ha : a ∈ I) :
    Spec.map (CommRingCat.ofHom (mapRingHom (Ideal.Quotient.mk I))) ≫ multiplierPhaseMap (F := F) a b =
      Spec.algebraMap (S ⧸ I) (Polynomial (S ⧸ I)) ≫ multiplierConstantMap (F := F) (Ideal.Quotient.mk I b) := by
  let f := Ideal.Quotient.mkₐ F I
  rw [show Spec.map (CommRingCat.ofHom (mapRingHom (Ideal.Quotient.mk I))) ≫
      multiplierPhaseMap (F := F) a b = _ from multiplierPhase_map f a b]
  change multiplierPhaseMap (F := F) (Ideal.Quotient.mk I a) _ = _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, multiplierPhase_zeroSlope]
  rfl

end DimensionGrowth.BettiPhaseGraph
