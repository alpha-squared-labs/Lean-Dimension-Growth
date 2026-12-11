/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCohomologyScalars
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-! Pullback in étale cohomology along a scheme isomorphism. On the
small site the inverse image sends a sheaf to its restrictions on
neighbourhoods whose structure maps have been composed with the
isomorphism. This description also transports its module structure. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

local instance : MorphismProperty.IsStableUnderComposition @Etale :=
  MorphismProperty.IsMultiplicative.toIsStableUnderComposition

variable {X Y : Scheme.{0}} (a : X ≅ Y)
local notation "JX" => X.smallEtaleTopology
local notation "JY" => Y.smallEtaleTopology

abbrev isoRestriction (A : Type*) [Category* A] :=
  (openSite a.hom).sheafPushforwardContinuous A JX JY

def isoSiteRoundTrip :
    openSite a.hom ⋙ openSite a.inv ≅ 𝟭 X.Etale :=
  (MorphismProperty.Over.mapComp (P := @Etale) ⊤ (inferInstance : Etale a.hom)
    (inferInstance : Etale a.inv) (𝟙 X) a.hom_inv_id.symm).symm ≪≫
      MorphismProperty.Over.mapId (P := @Etale) ⊤ X

def isoRestrictionEquiv (A : Type*) [Category* A] :
    Sheaf JY A ≌ Sheaf JX A :=
  CategoryTheory.Equivalence.mk (isoRestriction a A) (isoRestriction a.symm A)
    ((Functor.sheafPushforwardContinuousComp' (isoSiteRoundTrip a.symm) A JY JX JY) ≪≫
      Functor.sheafPushforwardContinuousId A JY).symm
    ((Functor.sheafPushforwardContinuousComp' (isoSiteRoundTrip a) A JX JY JX) ≪≫
      Functor.sheafPushforwardContinuousId A JX)

instance (A : Type*) [Category* A] : (isoRestriction a A).IsEquivalence :=
  (isoRestrictionEquiv a A).isEquivalence_functor

/-- Send a constant to its section on each transformed neighbourhood. -/
def isoRestrictionConstant (A : Type*) [Category* A] [HasWeakSheafify JX A]
    [HasWeakSheafify JY A] (M : A) :
    (constantSheaf JX A).obj M ⟶ (isoRestriction a A).obj ((constantSheaf JY A).obj M) :=
  ⟨sheafifyLift JX (Functor.whiskerLeft (openSite a.hom).op
    (toSheafify JY ((Functor.const Y.Etaleᵒᵖ).obj M))) ((isoRestriction a A).obj _).property⟩

set_option quotPrecheck false in
local notation "AB" => AddCommGrpCat.{0}
local notation "P" => isoRestriction a AB
set_option quotPrecheck false in
local notation "c" => isoRestrictionConstant a AB (AddCommGrpCat.of (ULift.{0} ℤ))
variable {R T : Type} [CommRing R] [CommRing T]

/-- The canonical restriction on cohomology, linear over the same
coefficient ring even in positive degree. -/
def isoModuleCohomologyPullback (G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)) (i : ℕ) :
    (moduleCohomology (R := R) (S := Y) G i) →ₗ[R]
      (moduleCohomology (R := R) (S := X) ((isoRestriction a (ModuleCat.{0} R)).obj G) i) where
  __ := Sheaf.H.pullback (P) c (underlyingAbelian G) i
  map_smul' r x := Sheaf.H.pullback_naturality (P) c (coefficientEnd G r).asHom x

/-- Naturality for the original sheaf map, including a change of finite
precision. This is the square needed for taking the integral limit. -/
theorem isoModuleCohomologyPullback_naturality (h : R →+* T)
    {G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)} {G' : Sheaf Y.smallEtaleTopology (ModuleCat.{0} T)}
    (v : G ⟶ (sheafCompose Y.smallEtaleTopology (ModuleCat.restrictScalars.{0} h)).obj G')
    (i : ℕ) (x : moduleCohomology (R := R) (S := Y) G i) :
    isoModuleCohomologyPullback a G' i (moduleCohomologyMap h v i x) =
      moduleCohomologyMap (G' := (isoRestriction a (ModuleCat.{0} T)).obj G') h
        ((isoRestriction a (ModuleCat.{0} R)).map v) i (isoModuleCohomologyPullback a G i x) :=
  Sheaf.H.pullback_naturality (P) c (underlyingCoefficientMap h v) x

end DimensionGrowth.EtaleCompactSections
