/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperDirectImageBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenCartesianBaseChange

/-! Commutation of finite (more generally, universally closed) direct
image with extension by zero from a cartesian open. No étaleness of the
covering morphism on the boundary is required. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U X V Y : Scheme.{0}} {j : U ⟶ X} {i : V ⟶ Y} [IsOpenImmersion j] [IsOpenImmersion i]
  {v : V ⟶ U} {f : Y ⟶ X} (sq : IsPullback v i j f) {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
abbrev etaleModuleDirectImage {A B : Scheme.{0}} (g : A ⟶ B) (R : Type) [CommRing R] :=
  (etaleBaseChange g).sheafPushforwardContinuous (ModuleCat.{0} R) B.smallEtaleTopology A.smallEtaleTopology

abbrev etaleModuleOpenRestriction {A B : Scheme.{0}} (k : A ⟶ B) [IsOpenImmersion k] (R : Type) [CommRing R] :=
  (openSite k).sheafPushforwardContinuous (ModuleCat.{0} R) A.smallEtaleTopology B.smallEtaleTopology

local notation "pf" g:arg => etaleModuleDirectImage g R
local notation "res" k:arg => etaleModuleOpenRestriction k R
local notation "ext" k:arg => extensionByZero k R

include sq in
/-- Restricting a direct image to the open computes the direct image on
the cartesian inverse image open. -/
def directImageOpenRestriction : pf f ⋙ res j ≅ res i ⋙ pf v := by
  letI := Functor.isContinuous_comp (openSite j) (etaleBaseChange f)
    U.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology
  let a := Functor.sheafPushforwardContinuousComp' (openCartesianSiteIso sq) M
    U.smallEtaleTopology V.smallEtaleTopology Y.smallEtaleTopology
  let b := Functor.sheafPushforwardContinuousComp (openSite j) (etaleBaseChange f) M
    U.smallEtaleTopology X.smallEtaleTopology Y.smallEtaleTopology
  exact b ≪≫ a.symm

/-- A module sheaf whose geometric stalks vanish outside an open is the
actual extension by zero of its restriction to that open. -/
theorem extensionByZeroCounit_isIso_of_boundary (j : U ⟶ X) [IsOpenImmersion j]
    (F : Sheaf X.smallEtaleTopology M) (outside : ∀ x : X, x ∉ Set.range j →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) :
    IsIso ((extensionByZeroAdjunction j).counit.app F) := by
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms M).isIso_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  by_cases hx : x ∈ Set.range j
  · exact localization_interior_isIso j F (geometricPoint x) ((geometricPoint_image x).symm ▸ hx)
  · exact (extensionByZero_boundary j ((res j).obj F) x hx).isIso (outside x hx) _

variable [UniversallyClosed f]

omit [IsOpenImmersion j] in
include sq in
/-- Sections of the upstairs extension by zero acquire no boundary stalk
after a universally closed direct image, including above ramification. -/
theorem properDirectImage_extensionByZero_boundary (F : Sheaf V.smallEtaleTopology M)
    (x : X) (hx : x ∉ Set.range j) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj ((pf f).obj ((ext i).obj F))) := by
  apply properDirectImage_zeroStalk f
  intro y hy
  apply extensionByZero_boundary i F y
  rintro ⟨b,rfl⟩
  exact hx ⟨v b,(congrArg (fun h : V ⟶ X ↦ h b) sq.w).trans hy⟩

include sq in
/-- The direct image of a sheaf extended by zero is the extension by zero
of its direct image. The top morphism may ramify along the complement. -/
def properDirectImageExtensionByZeroIso (F : Sheaf V.smallEtaleTopology M) :
    (ext j).obj ((pf v).obj F) ≅ (pf f).obj ((ext i).obj F) := by
  let G := (pf f).obj ((ext i).obj F)
  have := localizationUnitIso i F
  let u := asIso ((extensionByZeroAdjunction (R := R) i).unit.app F)
  let e : (pf v).obj F ≅ (res j).obj G :=
    (pf v).mapIso u ≪≫ ((directImageOpenRestriction (R := R) sq).app ((ext i).obj F)).symm
  have := extensionByZeroCounit_isIso_of_boundary j G (properDirectImage_extensionByZero_boundary sq F)
  exact (ext j).mapIso e ≪≫ asIso ((extensionByZeroAdjunction j).counit.app G)

include sq in
/-- The comparison is natural in the original sheaf on the open cover. -/
def properDirectImageExtensionByZero :
    pf v ⋙ ext j ≅ ext i ⋙ pf f := by
  let E := extensionByZero i R
  let I := res i
  let J := res j
  let L := extensionByZero j R
  let A := pf v
  let D := pf f
  let α := extensionByZeroAdjunction (R := R) i
  let β := extensionByZeroAdjunction (R := R) j
  let cmp := directImageOpenRestriction (R := R) sq
  have η (F) : IsIso (α.unit.app F) := localizationUnitIso i F
  have : IsIso α.unit := NatIso.isIso_of_isIso_app α.unit
  let a : A ≅ (E ⋙ D) ⋙ J :=
    (Functor.leftUnitor A).symm ≪≫ Functor.isoWhiskerRight (asIso α.unit) A ≪≫
      Functor.associator E I A ≪≫ Functor.isoWhiskerLeft E cmp.symm ≪≫ (Functor.associator E D J).symm
  let ε := Functor.whiskerLeft (E ⋙ D) β.counit
  have ep (F) : IsIso (ε.app F) := extensionByZeroCounit_isIso_of_boundary j _
    (properDirectImage_extensionByZero_boundary sq F)
  have : IsIso ε := NatIso.isIso_of_isIso_app ε
  exact Functor.isoWhiskerRight a L ≪≫ Functor.associator (E ⋙ D) J L ≪≫ asIso ε ≪≫ Functor.rightUnitor _

end DimensionGrowth.EtaleCompactSections
