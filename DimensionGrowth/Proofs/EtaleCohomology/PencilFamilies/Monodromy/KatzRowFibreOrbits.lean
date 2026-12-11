/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzSingleBranchDegree
import StacksFrontier.FieldTheory.InseparableDegreeTensorLength

/-! Fibre-length divisibility for a finite curve cover with transitive
deck transformations over a geometric closed point. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restricting a deck transformation to a scheme fibre preserves the
lengths of its Artinian local rings, including at ramified points. -/
theorem fibreLength_eq_of_deck {X Y : Scheme.{0}} (p : X ⟶ Y) (y : Y) (x z : p.fiber y)
    (e : X ≅ X) (he : e.hom ≫ p = p) (hx : e.hom (p.fiberι y x) = p.fiberι y z) :
    (Module.length ((p.fiber y).presheaf.stalk x) ((p.fiber y).presheaf.stalk x)).toNat =
      (Module.length ((p.fiber y).presheaf.stalk z) ((p.fiber y).presheaf.stalk z)).toNat := by
  let j := Y.fromSpecResidueField y
  let t : p.fiber y ⟶ p.fiber y := pullback.map p j p j e.hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id,he]) (by simp)
  have : IsIso t := inferInstanceAs (IsIso (pullback.map _ _ _ _ _ _ _ _ _))
  have eq : t ≫ p.fiberι y = p.fiberι y ≫ e.hom := pullback.lift_fst ..
  have pt : t x = z := (p.fiberι y).isEmbedding.injective
    ((congrArg (fun u : p.fiber y ⟶ X ↦ u x) eq).trans hx)
  rw [← pt]
  exact congrArg ENat.toNat (Module.length_self_eq_of_ringEquiv
    (asIso (t.stalkMap x)).symm.commRingCatIsoToRingEquiv)

/-- At a geometric closed point the ramification index divides the
degree when the deck transformations act transitively above that point. -/
theorem curveLocalIndex_dvd_of_deck {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}}
    (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k)) [IsCurve k pX] [IsCurve k pY]
    [Smooth pX] [Smooth pY] (p : X ⟶ Y) (hp : p ≫ pY = pX) [IsDominant p] [IsFinite p]
    (r : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank p r] (x : X) (hy : IsClosed ({p x} : Set Y))
    (orbit : ∀ z : X, p x = p z → ∃ e : X ≅ X, e.hom ≫ p = p ∧ e.hom x = z) :
    curveLocalIndex p x ∣ r := by
  classical
  let y := p x
  let : Algebra k (Y.presheaf.stalk y) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ pY.appTop ≫ Y.presheaf.germ ⊤ y (by simp)).hom.toAlgebra
  have : IsAlgClosed (Y.residueField y) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective _ (closedPointResidue_bijective pY y hy))
  have := isClosed_singleton_iff_isClosedImmersion.mp hy
  have : IsClosedImmersion (p.fiberι y) := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (IsPullback.of_hasPullback p (Y.fromSpecResidueField y)).flip inferInstance
  have hclosed := (p.fiberι y).isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := p.asFiber x))
  rw [Set.image_singleton,p.fiberι_asFiber] at hclosed
  let := Fintype.ofFinite (p.fiber y)
  rw [← curveFibreLength_eq_index pX pY p hp x hclosed,← geometricFiniteFibre_totalLength p r y,
    finsum_eq_sum_of_fintype]
  apply Finset.dvd_sum
  intro z _
  obtain ⟨e,he,pt⟩ := orbit (p.fiberι y z) ((p.fiberHomeo y z).property.symm)
  exact dvd_of_eq (fibreLength_eq_of_deck p y (p.asFiber x) z e he ((congrArg e.hom (p.fiberι_asFiber x)).trans pt))

end DimensionGrowth.Katz
