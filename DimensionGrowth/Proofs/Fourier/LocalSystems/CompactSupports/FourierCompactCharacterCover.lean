/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCharacterEigenspace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteDirectImageModules
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteDirectImageModules
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionDeck

/-! Compact Shapiro identifies the finite-coefficient Artin–Schreier character
with weighted geometric deck pullbacks on the compactified covering scheme. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X V Y : Scheme.{0}} {j : U ⟶ X} {i : V ⟶ Y} [IsOpenImmersion j] [IsOpenImmersion i]
    {h : V ⟶ U} {g : Y ⟶ X} [IsFinite g] (sq : IsPullback h i j g) (Λ : Type) [CommRing Λ] (d : ℕ)
local notation "M" => ModuleCat.{0} Λ
local notation "Ab" => AddCommGrpCat.{0}
local notation "fo" T:arg => sheafCompose (Scheme.smallEtaleTopology T) (forget₂ (M) (Ab))
local notation "liftN" => EtaleBaseChange.finite_coverLiftNeighborhoods g

/-- Compact Shapiro over the original coefficient ring on any finite model. -/
def compactFiniteShapiro (F : Sheaf V.smallEtaleTopology (M)) :
    (fourierCompactModuleFunctor j Λ d).obj ((etaleModuleDirectImage h Λ).obj F) ≃ₗ[Λ]
      (fourierCompactModuleFunctor i Λ d).obj F :=
  (((fourierModuleCohomologyFunctor X Λ d).mapIso (properDirectImageExtensionByZeroIso sq F)) ≪≫
    (EndpointOrthogonality.finiteImageModuleCohomology g Λ d).app ((extensionByZero i Λ).obj F)).toLinearEquiv

private theorem compactFiniteShapiro_apply (F : Sheaf V.smallEtaleTopology (M))
    (x : (fourierCompactModuleFunctor j Λ d).obj ((etaleModuleDirectImage h Λ).obj F)) :
    compactFiniteShapiro sq Λ d F x = finiteDirectImageCohomology g (liftN) (compactAbelianSheaf i F) d
      (Sheaf.H.map.{0,0,0,1} ((fo X).map (properDirectImageExtensionByZeroIso sq F).hom) d x) := rfl

variable (a : V ≅ V) (b : Y ≅ Y) (hi : a.hom ≫ i = i ≫ b.hom)
    (ha : a.hom ≫ h = h) (hb : b.hom ≫ g = g)
local notation "res" T:arg => isoRestriction T (Ab)
local notation "Z" => AddCommGrpCat.of (ULift.{0} ℤ)

set_option maxHeartbeats 800000 in
include hb in
/-- Shapiro transports an actual open deck action to pullback by the extending
automorphism of the model. The map on compact coefficients comes from the
extension-by-zero adjunction, in every degree and at every coefficient precision. -/
theorem compactFiniteShapiro_deck (F : Sheaf V.smallEtaleTopology (M))
    (u : (isoRestriction a (M)).obj F ⟶ F)
    (x : (fourierCompactModuleFunctor j Λ d).obj ((etaleModuleDirectImage h Λ).obj F)) :
    let w := (openDeckExtensionIso a b hi F).inv ≫ (extensionByZero i Λ).map u
    compactFiniteShapiro sq Λ d F
      ((fourierCompactModuleFunctor j Λ d).map ((directImageDeckComparison h a ha (M)).hom.app F ≫
        (etaleModuleDirectImage h Λ).map u) x) =
      Sheaf.H.map.{0,0,0,1} ((fo Y).map w) d (Sheaf.H.pullback.{0,0,0,0,1,0,1} (res b) (isoRestrictionConstant b (Ab) (Z))
        (compactAbelianSheaf i F) d (compactFiniteShapiro sq Λ d F x)) := by
  dsimp only
  rw [compactFiniteShapiro_apply,compactFiniteShapiro_apply]
  let w := (openDeckExtensionIso a b hi F).inv ≫ (extensionByZero i Λ).map u
  let cmp := (fo X).mapIso (properDirectImageExtensionByZeroIso sq F)
  let pf := (etaleBaseChange g).sheafPushforwardContinuous (Ab) X.smallEtaleTopology Y.smallEtaleTopology
  let act := (directImageDeckComparison h a ha (M)).hom.app F ≫ (etaleModuleDirectImage h Λ).map u
  let forward := (directImageDeckIso g b hb).hom.app (compactAbelianSheaf i F) ≫ pf.map ((fo Y).map w)
  have ms : (extensionByZero j Λ).map act ≫ (properDirectImageExtensionByZeroIso sq F).hom =
      (properDirectImageExtensionByZeroIso sq F).hom ≫
        (directImageDeckComparison g b hb (M)).hom.app ((extensionByZero i Λ).obj F) ≫
        (etaleModuleDirectImage g Λ).map w :=
    properDirectImageExtensionByZeroIso_deckMap sq a b hi ha hb u
  have eq := (fo X).congr_map ms
  simp only [Functor.map_comp] at eq
  have square : (extensionByZero j Λ ⋙ fo X).map act ≫ cmp.hom = cmp.hom ≫ forward := eq
  have sh := (Sheaf.functorH.{0} X.smallEtaleTopology d).congr_map square
  simp only [Functor.map_comp] at sh
  have e := ConcreteCategory.congr_hom sh x
  change Sheaf.H.map.{0,0,0,1} cmp.hom d (Sheaf.H.map.{0,0,0,1} ((extensionByZero j Λ ⋙ fo X).map act) d x) =
    Sheaf.H.map.{0,0,0,1} forward d (Sheaf.H.map.{0,0,0,1} cmp.hom d x) at e
  change finiteDirectImageCohomology g (liftN) (compactAbelianSheaf i F) d
    (Sheaf.H.map.{0,0,0,1} cmp.hom d (Sheaf.H.map.{0,0,0,1} ((extensionByZero j Λ ⋙ fo X).map act) d x)) = _
  let z : Sheaf.H.{0} (pf.obj (compactAbelianSheaf i F)) d := Sheaf.H.map.{0,0,0,1} cmp.hom d x
  have first := congrArg (finiteDirectImageCohomology g (liftN) (compactAbelianSheaf i F) d) e
  refine first.trans ?_
  exact finiteDirectImageCohomology_deck g b hb (liftN) (G := compactAbelianSheaf i F) (G' := compactAbelianSheaf i F) ((fo Y).map w) d z

end DimensionGrowth.Fourier
