/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-! Translation in the intercept changes the universal incidence to the zero
section of the affine line, over every spatial chart. Its actual principal open
complement is the pullback of the punctured line over the ground field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth.BettiIncidenceBaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k A : Type) [CommRing k] [CommRing A] [Algebra k A] (f : A)

def transverseCoordinate : Polynomial k →+* Polynomial A :=
  (Polynomial.algEquivAevalXAddC (-f)).toRingHom.comp
    (Polynomial.mapRingHom (algebraMap k A))

@[simp] theorem transverseCoordinate_X :
    transverseCoordinate k A f Polynomial.X = Polynomial.X - C f := by
  simp [transverseCoordinate, sub_eq_add_neg]

/-- The intercept graph is precisely the zero fibre of the transverse coordinate. -/
theorem transverseCoordinate_onGraph :
    (Polynomial.evalRingHom f).comp (transverseCoordinate k A f) =
      (algebraMap k A).comp (Polynomial.evalRingHom 0) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [transverseCoordinate]
  · simp

/-- Before removing the graph, the ambient scheme is a product in the translated coordinate. -/
theorem transverseCoordinate_product :
    IsPullback (Spec.algebraMap A (Polynomial A))
      (Spec.map (CommRingCat.ofHom (transverseCoordinate k A f)))
      (Spec.algebraMap k A) (Spec.algebraMap k (Polynomial k)) := by
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k A (Polynomial k) (Polynomial A))
  let t := Scheme.Spec.mapIso (Polynomial.algEquivAevalXAddC (-f)).toRingEquiv.toCommRingCatIso.op
  apply sq.of_iso' t (.refl _) (.refl _) (.refl _)
  · simp only [Iso.refl_hom, Category.comp_id]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun a => by change (Polynomial.algEquivAevalXAddC (-f)) (C a) = C a; simp)
  · simp only [Iso.refl_hom, Category.comp_id]
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    rfl
  · simp
  · simp [Spec.algebraMap]

local notation "J" => Polynomial.X - Polynomial.C f
local notation "h" => Spec.algebraMap (Polynomial A) (Localization.Away (J))
local notation "g" => Spec.algebraMap (Polynomial k) (Localization.Away (X : Polynomial k))

/-- On the incidence chart the actual principal open is Cartesian over the punctured line. -/
theorem transverseComplement_product :
    ∃ e : Spec (.of (Localization.Away (J))) ⟶ Spec (.of (Localization.Away (X : Polynomial k))),
      IsPullback (h) e (Spec.map (CommRingCat.ofHom (transverseCoordinate k A f))) (g) := by
  let φ := transverseCoordinate k A f
  have hx : φ X = J := transverseCoordinate_X k A f
  let : IsLocalization.Away (φ X) (Localization.Away (J)) := by rw [hx]; infer_instance
  let b := IsLocalization.Away.map (Localization.Away (X : Polynomial k)) (Localization.Away (J)) φ X
  have : IsLocalization ((Submonoid.powers (X : Polynomial k)).map φ) (Localization.Away (J)) := by
    rw [Submonoid.map_powers, hx]
    infer_instance
  refine ⟨Spec.map (CommRingCat.ofHom b), ?_⟩
  apply isPullback_SpecMap_of_isPushout
  apply CommRingCat.isPushout_of_isLocalization φ b _ (Submonoid.powers (X : Polynomial k))
  apply RingHom.ext
  intro q
  simp [b, IsLocalization.Away.map]

end DimensionGrowth.BettiIncidenceBaseChange
