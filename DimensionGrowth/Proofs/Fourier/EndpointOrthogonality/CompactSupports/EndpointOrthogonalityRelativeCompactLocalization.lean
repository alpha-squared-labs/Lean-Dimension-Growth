/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherBaseChange
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-! Relative compact direct image and localization at the successive free coefficients
of an endpoint. All direct images are taken in bounded-below derived categories of
module sheaves on the small étale sites. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Pretriangulated
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Triangle
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {S : ShortComplex C} (h : S.ShortExact)

/-- The triangle of a short exact sequence lies in the bounded-below category. -/
def boundedLocalizationTriangle : Triangle (DerivedCategory.Plus C) :=
  Triangle.mk ((DerivedCategory.Plus.singleFunctor C 0).map S.f)
    ((DerivedCategory.Plus.singleFunctor C 0).map S.g)
    (DerivedCategory.Plus.ι.preimage (h.singleδ ≫
      ((DerivedCategory.Plus.ι (C := C)).commShiftIso (1 : ℤ)).inv.app
        ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₁)))

theorem boundedLocalizationTriangle_distinguished :
    boundedLocalizationTriangle h ∈ distTriang (DerivedCategory.Plus C) := by
  change (DerivedCategory.Plus.ι.mapTriangle.obj _) ∈ distTriang (DerivedCategory C)
  apply isomorphic_distinguished _ h.singleTriangle_distinguished
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp; rfl) (by simp; rfl) ?_
  simp
  change (DerivedCategory.Plus.ι (C := C)).map ((DerivedCategory.Plus.ι (C := C)).preimage _) ≫ _ = _
  rw [Functor.map_preimage]
  simp [boundedLocalizationTriangle]
  exact Category.comp_id _

end Triangle

attribute [local instance] HasDerivedCategory.standard

variable {Y X B : Scheme.{0}} (p : X ⟶ B) (R : Type) [CommRing R]
local notation "Sh" X:arg => Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{0} R)

/-- Derived direct image of a sheaf in degree zero along the compactified projection. -/
abbrev relativeImage := DerivedCategory.Plus.singleFunctor (Sh X) 0 ⋙
  (EtaleBaseChange.push p R).rightDerivedFunctorPlus

/-- For a chosen relative compactification, this is the derived direct image
of the actual extension by zero. -/
abbrev relativeCompactImage (j : Y ⟶ X) [IsOpenImmersion j] [IsProper p] :=
  extensionByZero j R ⋙ relativeImage p R

/-- The pushforward of the open contribution vanishes exactly when the
projection to the boundary quotient becomes an isomorphism. -/
theorem relativeLocalization_iff {U : Scheme.{0}} (i : U ⟶ X) [IsOpenImmersion i]
    (F : Sh X) :
    IsZero ((relativeImage p R).obj (openLocalization i F).X₁) ↔
      IsIso ((relativeImage p R).map (openLocalization i F).g) := by
  let D := (EtaleBaseChange.push p R).rightDerivedFunctorPlus
  let L := openLocalization_shortExact i F
  exact Triangle.isZero₁_iff_isIso₂ _ (D.map_distinguished _ (boundedLocalizationTriangle_distinguished L))

/-- The relative cohomology sheaf in cohomological degree `d`. -/
abbrev relativeDegree (d : ℤ) := relativeImage p R ⋙ DerivedCategory.Plus.homologyFunctor (Sh B) d

/-- Two adjacent degrees of open vanishing suffice for each individual
relative cohomology sheaf. -/
theorem relativeLocalization_degreeIso {U : Scheme.{0}} (i : U ⟶ X) [IsOpenImmersion i]
    (F : Sh X) (d : ℤ) (z : IsZero ((relativeDegree p R d).obj (openLocalization i F).X₁))
    (z' : IsZero ((relativeDegree p R (d+1)).obj (openLocalization i F).X₁)) :
    IsIso ((relativeDegree p R d).map (openLocalization i F).g) := by
  let D := (EtaleBaseChange.push p R).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := D.mapTriangle.obj (boundedLocalizationTriangle (openLocalization_shortExact i F))
  have mem := D.map_distinguished _ (boundedLocalizationTriangle_distinguished (openLocalization_shortExact i F))
  have h₁ := (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T mem d).mpr (z.eq_of_src _ _)
  have h₂ := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T mem d (d+1)).mpr (z'.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor (Sh B) d).map T.mor₂)

/-- Removing the principal opens in order leaves a sheaf on their common complement. -/
def pivotBoundary : List X.Opens → Sh X → Sh X
  | [], F => F
  | U :: us, F => pivotBoundary us (openLocalization U.ι F).X₃

/-- The canonical quotient from the original coefficients to the final boundary. -/
def pivotQuotient : (us : List X.Opens) → (F : Sh X) → F ⟶ pivotBoundary R us F
  | [], F => 𝟙 F
  | U :: us, F => (openLocalization U.ι F).g ≫ pivotQuotient us _

/-- Each open term is formed after the preceding open terms have been removed. -/
def pivotVanishing : List X.Opens → Sh X → Prop
  | [], _ => True
  | U :: us, F => IsZero ((relativeImage p R).obj (openLocalization U.ι F).X₁) ∧
      pivotVanishing us (openLocalization U.ι F).X₃

/-- The localized projection is an isomorphism of relative derived images. -/
theorem pivotQuotient_relativeIso (us : List X.Opens) (F : Sh X)
    (vanish : pivotVanishing p R us F) : IsIso ((relativeImage p R).map (pivotQuotient R us F)) := by
  induction us generalizing F with
  | nil => simp only [pivotQuotient]; infer_instance
  | cons U us ih =>
    have := (relativeLocalization_iff p R U.ι F).mp vanish.1
    have := ih _ vanish.2
    simp only [pivotQuotient, Functor.map_comp]
    infer_instance

/-- Relative vanishing needed to calculate just one cohomology sheaf on a flag. -/
def pivotDegreeVanishing (d : ℤ) : List X.Opens → Sh X → Prop
  | [], _ => True
  | U :: us, F => IsZero ((relativeDegree p R d).obj (openLocalization U.ι F).X₁) ∧
      IsZero ((relativeDegree p R (d+1)).obj (openLocalization U.ι F).X₁) ∧
      pivotDegreeVanishing d us (openLocalization U.ι F).X₃

theorem pivotQuotient_relativeDegreeIso (d : ℤ) (us : List X.Opens) (F : Sh X)
    (vanish : pivotDegreeVanishing p R d us F) : IsIso ((relativeDegree p R d).map (pivotQuotient R us F)) := by
  induction us generalizing F with
  | nil => simp only [pivotQuotient]; infer_instance
  | cons U us ih =>
    have := relativeLocalization_degreeIso p R U.ι F d vanish.1 vanish.2.1
    have := ih _ vanish.2.2
    simp only [pivotQuotient, Functor.map_comp]
    infer_instance

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

/-- At a geometric point of the simultaneous zero locus the quotient is stalkwise invertible. -/
theorem pivotQuotient_stalkIso (us : List X.Opens) (F : Sh X)
    (outside : ∀ U ∈ us, s default ∉ U) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (pivotQuotient R us F)) := by
  induction us generalizing F with
  | nil => simp only [pivotQuotient]; infer_instance
  | cons U us ih =>
    have := openLocalization_boundary_isIso U.ι s F (by simpa using outside U (by simp))
    have := ih (openLocalization U.ι F).X₃ (fun V hv ↦ outside V (by simp [hv]))
    simp only [pivotQuotient, Functor.map_comp]
    infer_instance

theorem pivotBoundary_preserves_stalkZero (us : List X.Opens) (F : Sh X)
    (zero : IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj F)) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (pivotBoundary R us F)) := by
  induction us generalizing F with
  | nil => exact zero
  | cons U us ih =>
    apply ih
    have : Epi ((Scheme.pointSmallEtale s).sheafFiber.map (openLocalization U.ι F).g) :=
      ((openLocalization_shortExact U.ι F).map_of_exact (Scheme.pointSmallEtale s).sheafFiber).epi_g
    exact IsZero.of_epi_eq_zero ((Scheme.pointSmallEtale s).sheafFiber.map (openLocalization U.ι F).g)
      (zero.eq_of_src _ _)

/-- The final boundary has zero stalk wherever some pivot is nonzero. -/
theorem pivotBoundary_stalkZero (us : List X.Opens) (F : Sh X) (inside : ∃ U ∈ us, s default ∈ U) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (pivotBoundary R us F)) := by
  induction us generalizing F with
  | nil => simp at inside
  | cons U us ih =>
    by_cases h : s default ∈ U
    · exact pivotBoundary_preserves_stalkZero R s us _ (openLocalization_zero_on_open U.ι s F (by simpa using h))
    · apply ih
      obtain ⟨V, hV, hx⟩ := inside
      exact ⟨V, (List.mem_cons.mp hV).resolve_left (fun e ↦ h (e ▸ hx)), hx⟩

end DimensionGrowth.EndpointOrthogonality
