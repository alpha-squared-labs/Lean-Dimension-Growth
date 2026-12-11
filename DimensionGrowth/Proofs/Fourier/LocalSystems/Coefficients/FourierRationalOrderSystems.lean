/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalMorphisms
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderSystemAdditive

/-! Rationalization of uniformly bounded compatible systems of constructible
complexes over the original character order, and of their middle lattices. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (B : BigEtaleSite.{0})
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "P" => boundedUniversalOrderSystems k m ι ψ
local notation "M" => originalOrderMiddleSystems k m ι ψ
local notation "T" => originalOrderBoundedUniversalEquivalence k m B ι ψ j odd nt
local notation "H" => originalOrderMiddleSystemEquivalence k m B ι ψ j odd nt
local notation "Q" => (binaryDenominators (P).FullSubcategory).Q

/-- The coefficient prime is inverted on whole compatible systems. -/
abbrev rationalBoundedOrderSystems := (binaryDenominators (P).FullSubcategory).Localization

/-- Rationalization of the category of lattices with levelwise middle support. -/
abbrev rationalMiddleOrderSystems := (binaryDenominators (M).FullSubcategory).Localization

/-- Normalized Fourier on uniformly bounded rationalized systems. -/
@[expose] def originalOrderRationalEquivalence : rationalBoundedOrderSystems k m ι ψ ≌ rationalBoundedOrderSystems k m ι ψ :=
  binaryLocalizedEquivalence (T).functor

/-- Normalized Fourier on rationalized middle lattices. -/
@[expose] def originalOrderRationalMiddleEquivalence : rationalMiddleOrderSystems k m ι ψ ≌ rationalMiddleOrderSystems k m ι ψ :=
  binaryLocalizedEquivalence (H).functor

/-- Simplicity in the rationalized middle category is preserved in both directions. -/
theorem originalOrderRationalMiddle_simple_iff (X : rationalMiddleOrderSystems k m ι ψ) :
    Simple ((originalOrderRationalMiddleEquivalence k m B ι ψ j odd nt).functor.obj X) ↔ Simple X :=
  simple_obj_iff _ X

/-- Inclusion of the middle lattices into all bounded universal-reduction lattices. -/
abbrev middleOrderSystemInclusion : (M).FullSubcategory ⥤ (P).FullSubcategory :=
  ObjectProperty.ιOfLE (show (M) ≤ (P) from fun _ h ↦ h.1)

local notation "I" => middleOrderSystemInclusion k m ι ψ
instance middleOrderSystemInclusion_additive : (I).Additive where map_add := rfl

/-- The localized middle category embeds fully faithfully into the localized ambient category. -/
abbrev rationalMiddleOrderInclusion : rationalMiddleOrderSystems k m ι ψ ⥤ rationalBoundedOrderSystems k m ι ψ :=
  binaryRationalFunctor (I)

def rationalMiddleOrderFullyFaithful : (rationalMiddleOrderInclusion k m ι ψ).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful _

/-- Objects in the rational ambient category admitting an integral middle lattice. -/
abbrev rationalMiddleOrderObjects : ObjectProperty (rationalBoundedOrderSystems k m ι ψ) := ((I) ⋙ (Q)).essImage

/-- After localization, the fully faithful inclusion has as its essential image
exactly the rational objects admitting an integral middle lattice. -/
theorem rationalMiddleOrderInclusion_essImage :
    (rationalMiddleOrderInclusion k m ι ψ).essImage = rationalMiddleOrderObjects k m ι ψ := by
  have e := Functor.essImage_eq_of_natIso (binaryRationalComparison (I))
  simpa only [Functor.essImage_comp_of_essSurj] using e

local notation "E" => originalOrderRationalEquivalence k m B ι ψ j odd nt

/-- Normalized Fourier on the rational ambient category preserves and reflects
the existence of a bounded middle lattice. -/
theorem originalOrderRationalMiddleObjects_transform_iff (Y : rationalBoundedOrderSystems k m ι ψ) :
    rationalMiddleOrderObjects k m ι ψ ((E).functor.obj Y) ↔ rationalMiddleOrderObjects k m ι ψ Y := by
  let J := (I) ⋙ (Q)
  have c (X : (M).FullSubcategory) : (E).functor.obj (J.obj X) ≅ J.obj ((H).functor.obj X) :=
    (binaryLocalizedEquivalenceComparison (T).functor).app ((I).obj X)
  constructor
  · rintro ⟨Z,⟨e⟩⟩
    let X := (H).functor.objPreimage Z
    exact ⟨X,⟨(E).functor.preimageIso (c X ≪≫ J.mapIso ((H).functor.objObjPreimageIso Z) ≪≫ e)⟩⟩
  · rintro ⟨X,⟨e⟩⟩
    exact ⟨(H).functor.obj X,⟨(c X).symm ≪≫ (E).functor.mapIso e⟩⟩

/-- The ambient equivalence on the full essential image of the middle lattices. -/
@[expose] def rationalAmbientMiddleEquivalence :
    (rationalMiddleOrderObjects k m ι ψ).FullSubcategory ≌ (rationalMiddleOrderObjects k m ι ψ).FullSubcategory := by
  apply (E).congrFullSubcategory
  funext X
  exact propext (originalOrderRationalMiddleObjects_transform_iff k m B ι ψ j odd nt X)

/-- Simplicity for the full middle subcategory inside the rational ambient category. -/
theorem rationalAmbientMiddle_simple_iff (X : (rationalMiddleOrderObjects k m ι ψ).FullSubcategory) :
    Simple ((rationalAmbientMiddleEquivalence k m B ι ψ j odd nt).functor.obj X) ↔ Simple X :=
  simple_obj_iff _ X

end DimensionGrowth.Fourier
