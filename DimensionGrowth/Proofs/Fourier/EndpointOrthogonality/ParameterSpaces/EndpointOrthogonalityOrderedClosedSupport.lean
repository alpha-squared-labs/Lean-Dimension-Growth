/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOrderedCharacterExcision
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveLocalization

/-! Identify the ordered pivot quotient with the direct image of the
original coefficient diagram on the complementary closed subscheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleBaseChange EtaleLinearHom EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X Z : Scheme.{0}} {J : Type} [SmallCategory J]
local notation "M" => ModuleCat.{0} R
local notation "pb" i:arg => arithmeticPullback i (M)
local notation "pf" i:arg => push i R
variable (F : J ⥤ ModSheaf X R) (us : List X.Opens) (i : Z ⟶ X)
    (disjoint : ∀ z : Z, ∀ O ∈ us, i z ∉ O)
local notation "Q" => orderedBoundaryDiagram us F
local notation "q" => orderedBoundaryMap us F

include disjoint in
/-- Restricting the actual quotient morphism to the common zero locus
gives an isomorphism of entire diagrams. -/
theorem orderedQuotient_pullback_isIso :
    IsIso (Functor.whiskerRight (q) (pb i)) := by
  have each (a : J) : IsIso ((pb i).map ((q).app a)) := by
    let P := pivotQuotient R us (F.obj a)
    have e : IsIso ((pb i).map P) := by
      apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Z).jointlyReflectIsomorphisms (M)).isIso_iff _).mpr
      rintro ⟨_,⟨z⟩⟩
      apply (NatIso.isIso_map_iff (arithmeticPullbackStalk i (M) (geometricPoint z)) _).mpr
      exact pivotQuotient_stalkIso R (geometricPoint z ≫ i) us (F.obj a)
        (fun O hO ↦ by simpa [Scheme.Hom.comp_apply] using disjoint z O hO)
    have w := congrArg (pb i).map (orderedBoundaryMap_app us F a)
    rw [Functor.map_comp] at w
    have : IsIso ((pb i).map ((q).app a) ≫ (pb i).map (eqToHom (orderedBoundary_obj us F a))) := w.symm ▸ e
    exact IsIso.of_isIso_comp_right _ ((pb i).map (eqToHom (orderedBoundary_obj us F a)))
  have (a : J) : IsIso ((Functor.whiskerRight (q) (pb i)).app a) := each a
  exact NatIso.isIso_of_isIso_app (Functor.whiskerRight (q) (pb i))

variable [IsClosedImmersion i]
    (support : ∀ (a : J) (x : X), x ∉ Set.range i →
      (∃ O ∈ us, x ∈ O) ∨ IsZero ((geometricStalks X R x).obj (F.obj a)))
include disjoint support in
/-- The isomorphism is induced by the closed adjunction unit on the
quotient and the inverse of the restricted quotient map. Vanishing of
the original coefficients off the ambient open is allowed. -/
@[no_expose] def orderedClosedDirectImage : (Q) ≅ (F ⋙ (pb i)) ⋙ (pf i) := by
  let η := Functor.whiskerLeft (Q) (smallEtaleModuleAdjunction i R).unit
  have cmp (a : J) : IsIso (η.app a) := by
    apply closedSupport_unitIso
    intro x hx
    rw [orderedBoundary_obj us F a]
    rcases support a x hx with covered | off
    · exact pivotBoundary_stalkZero R (geometricPoint x) us (F.obj a) (by simpa using covered)
    · exact pivotBoundary_preserves_stalkZero R (geometricPoint x) us (F.obj a) off
  have := NatIso.isIso_of_isIso_app η
  have := orderedQuotient_pullback_isIso F us i disjoint
  exact asIso η ≪≫ Functor.isoWhiskerRight (asIso (Functor.whiskerRight (q) (pb i))).symm (pf i)

end DimensionGrowth.EndpointOrthogonality
