/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneCutStalks
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCharacterExcision

/-! Closed localization of an entire supported étale selector. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Deligne
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {Y : Scheme.{0}} {R : Type} [CommRing R]
local notation "Sh" => ModSheaf Y R
local notation "edge" O:arg => constructibleBoundaryFunctor (R:=R) O

/-- A selected coefficient supported outside an open is naturally its own
closed localization quotient, at every precision. -/
def OpenClosedCut.supportedBoundaryIso (T : OpenClosedCut Y) (O : Y.Opens)
    (outside : ∀ y ∈ T.support, y ∉ O) : T.selector R ≅ T.selector R ⋙ (edge O) := by
  let g := Functor.whiskerLeft (T.selector R) (openBoundaryQuotient (R:=R) O)
  have iso (F : Sh) : IsIso (g.app F) := by
    apply (geometricStalks_conservative.isIso_iff _).mpr
    intro y
    by_cases inside : y ∈ O
    · have on : geometricPoint y default ∈ Set.range O.ι := by rwa [Scheme.Opens.range_ι,geometricPoint_image]
      have off : geometricPoint y default ∉ T.support := by rw [geometricPoint_image]; exact fun h ↦ outside y h inside
      exact (((T.selector_stalks R F) _ (geometricPoint y)).2 off).isIso
        (openLocalization_zero_on_open O.ι (geometricPoint y) _ on) _
    · exact openLocalization_boundary_isIso O.ι (geometricPoint y) _ (by rwa [Scheme.Opens.range_ι,geometricPoint_image])
  have : IsIso g := NatIso.isIso_of_isIso_app _
  exact asIso g

end DimensionGrowth.Deligne
