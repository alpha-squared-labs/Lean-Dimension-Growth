/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteParameterCompactImage
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierClosedSupportImage

/-! A boundary finite over the parameter scheme has no positive higher
direct images. In degrees at least two the compact image of the restriction
of any ambient sheaf is the ordinary higher direct image of that sheaf. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B X U Z : Scheme.{0}} (p : X ⟶ B) (j : U ⟶ X) [IsOpenImmersion j]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ p)]
  (cover : ∀ x : X, x ∉ Set.range i → x ∈ Set.range j)
  {Λ : Type} [CommRing Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "M" => ModuleCat.{0} Λ
local notation "L" => openLocalization j F
local notation "Q" => (L).X₃
local notation "R" n:arg => (push p Λ).rightDerived n

include cover in
/-- A localization quotient supported on a closed scheme finite over the
base is acyclic for the compactifying projection, with arbitrary coefficients. -/
theorem finiteBoundary_relativeAcyclic (d : ℕ) : IsZero ((R (d+1)).obj (Q)) := by
  have outside (x : X) (hx : x ∉ Set.range i) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (Q)) :=
    openLocalization_zero_on_open j (geometricPoint x) F (by simpa using cover x hx)
  have := closedSupport_unitIso i (Q) outside
  let G := (arithmeticPullback i M).obj (Q)
  let e := asIso ((smallEtaleModuleAdjunction i Λ).unit.app (Q))
  let cmp := (finiteParameterHigherPush (p := p) (a := i) (q := i ≫ p) (s := 𝟙 B) Λ
    (Category.comp_id _).symm (d+1)).app G
  let z := (push (𝟙 B) Λ).map_isZero (finite_higherDirectImage_zero (i ≫ p) Λ G d)
  exact (z.of_iso cmp).of_iso ((R (d+1)).mapIso e)

include cover in
/-- The canonical inclusion of extension by zero induces an isomorphism
of the actual relative cohomology sheaves in all degrees at least two. -/
theorem finiteBoundary_relativeLocalization_isIso (d : ℕ) :
    IsIso ((relativeDegree p Λ ((d+2 : ℕ) : ℤ)).map (L).f) := by
  let D := (push p Λ).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := D.mapTriangle.obj (boundedLocalizationTriangle (openLocalization_shortExact j F))
  have mem := D.map_distinguished _ (boundedLocalizationTriangle_distinguished (openLocalization_shortExact j F))
  have ac (a : ℕ) : IsZero ((DerivedCategory.homologyFunctor _ ((a+1 : ℕ) : ℤ)).obj T.obj₃) :=
    (finiteBoundary_relativeAcyclic p j i cover F a).of_iso (Deligne.boundedRightDerivedIso (push p Λ) (Q) (a+1))
  let low : ℤ := (d+1 : ℕ)
  let high : ℤ := (d+2 : ℕ)
  have step : low+1=high := by dsimp [low,high]; omega
  have := (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T mem low high step).mpr
    ((ac d).eq_of_src _ _)
  have := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T mem high).mpr
    ((ac (d+1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ high).map T.mor₁)

include cover in
/-- Comparison with classical higher direct images, including the restriction
of the original ambient sheaf to the open interior. -/
@[no_expose] def finiteBoundary_relativeCompactHigher (d : ℕ) :
    (R (d+2)).obj ((extensionByZero j Λ).obj ((arithmeticPullback j M).obj F)) ≅ (R (d+2)).obj F := by
  have := finiteBoundary_relativeLocalization_isIso p j i cover F d
  let e := (extensionByZero j Λ).mapIso ((arithmeticPullbackOpenRestriction M j).app F)
  exact (R (d+2)).mapIso e ≪≫ (Deligne.boundedRightDerivedIso (push p Λ) (L).X₁ (d+2)).symm ≪≫
    asIso ((relativeDegree p Λ ((d+2 : ℕ) : ℤ)).map (L).f) ≪≫ Deligne.boundedRightDerivedIso (push p Λ) F (d+2)

end DimensionGrowth.EndpointOrthogonality
