/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTriangleFrobeniusSpectra
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCharacterExcision

/-! The open localization triangle as a functor of its coefficient sheaf.
In particular every reduction map in an adic coefficient tower induces the
specified morphism of all three terms, including the connecting morphism. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
namespace DimensionGrowth.Deligne
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

namespace LocalizationTower

def localizationInclusionIso {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex C} (h : S.ShortExact) :
    DerivedCategory.Plus.ι.mapTriangle.obj (boundedLocalizationTriangle h) ≅ h.singleTriangle := by
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp; rfl) (by simp; rfl) ?_
  simp
  change (DerivedCategory.Plus.ι (C := C)).map ((DerivedCategory.Plus.ι (C := C)).preimage _) ≫ _ = _
  rw [Functor.map_preimage]
  simp [boundedLocalizationTriangle]
  exact Category.comp_id _

variable {X Y : Scheme.{0}} (O : X.Opens) (f : X ⟶ Y) (R : Type) [CommRing R]
local notation "Sh" S:arg => Sheaf (Scheme.smallEtaleTopology S) (ModuleCat.{0} R)

def localizationSequenceFunctor : Sh X ⥤ ShortComplex (Sh X) where
  obj F := openLocalization O.ι F
  map u := ShortComplex.homMk (_ : _ ⟶ _) u ((constructibleBoundaryFunctor (R:=R) O).map u)
    ((extensionByZeroAdjunction (R:=R) O.ι).counit.naturality u) ((openBoundaryQuotient (R:=R) O).naturality u)
  map_id F := ShortComplex.hom_ext _ _
    ((etaleModuleOpenRestriction O.ι R ⋙ extensionByZero O.ι R).map_id F) rfl ((constructibleBoundaryFunctor O).map_id F)
  map_comp a b := ShortComplex.hom_ext _ _
    ((etaleModuleOpenRestriction O.ι R ⋙ extensionByZero O.ι R).map_comp a b) rfl ((constructibleBoundaryFunctor O).map_comp a b)

def singleLocalizationFunctor : Sh X ⥤ Triangle (DerivedCategory (Sh X)) where
  obj F := (openLocalization_shortExact O.ι F).singleTriangle
  map {F H} u := ShortComplex.ShortExact.singleTriangle.map (openLocalization_shortExact O.ι F)
    (openLocalization_shortExact O.ι H) ((localizationSequenceFunctor O R).map u)
  map_id F := by
    apply TriangleMorphism.ext
    · exact (localizationSequenceFunctor O R ⋙ ShortComplex.π₁ ⋙ DerivedCategory.singleFunctor _ 0).map_id F
    · exact (localizationSequenceFunctor O R ⋙ ShortComplex.π₂ ⋙ DerivedCategory.singleFunctor _ 0).map_id F
    · exact (localizationSequenceFunctor O R ⋙ ShortComplex.π₃ ⋙ DerivedCategory.singleFunctor _ 0).map_id F
  map_comp a b := by
    apply TriangleMorphism.ext
    · exact (localizationSequenceFunctor O R ⋙ ShortComplex.π₁ ⋙ DerivedCategory.singleFunctor _ 0).map_comp a b
    · exact (localizationSequenceFunctor O R ⋙ ShortComplex.π₂ ⋙ DerivedCategory.singleFunctor _ 0).map_comp a b
    · exact (localizationSequenceFunctor O R ⋙ ShortComplex.π₃ ⋙ DerivedCategory.singleFunctor _ 0).map_comp a b

def liftTriangleCoefficients {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ⥤ B) (I : C ⥤ B) [I.Full] [I.Faithful] (L : A → C) (e : ∀ a, I.obj (L a) ≅ F.obj a) : A ⥤ C where
  obj := L
  map {a b} f := I.preimage ((e a).hom ≫ F.map f ≫ (e b).inv)
  map_id a := by apply I.map_injective; simp
  map_comp f g := by apply I.map_injective; simp

def boundedLocalizationFunctor : Sh X ⥤ Triangle (DerivedCategory.Plus (Sh X)) :=
  liftTriangleCoefficients (singleLocalizationFunctor O R) DerivedCategory.Plus.ι.mapTriangle
    (fun F ↦ boundedLocalizationTriangle (openLocalization_shortExact O.ι F))
    (fun F ↦ localizationInclusionIso (openLocalization_shortExact O.ι F))

end LocalizationTower
open LocalizationTower
variable {X Y : Scheme.{0}} (O : X.Opens) (f : X ⟶ Y) (R : Type) [CommRing R]
local notation "Sh" S:arg => Sheaf (Scheme.smallEtaleTopology S) (ModuleCat.{0} R)

/-- Levelwise proper direct image of the open localization sequence, with its
functorial maps even when the coefficient ring is the integral group algebra. -/
def localizationTriangleFunctor : Sh X ⥤ Triangle (DerivedCategory (Sh Y)) :=
  boundedLocalizationFunctor O R ⋙ ((push f R).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).mapTriangle

theorem localizationTriangleFunctor_distinguished (F : Sh X) :
    (localizationTriangleFunctor O f R).obj F ∈ distTriang _ :=
  ((push f R).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map_distinguished _
    (boundedLocalizationTriangle_distinguished (openLocalization_shortExact O.ι F))

theorem localizationTriangleFunctor_open (F : Sh X) (i : ℤ) :
    (DerivedCategory.homologyFunctor (Sh Y) i).obj (((localizationTriangleFunctor O f R).obj F).obj₁) =
      (relativeDegree f R i).obj (openLocalization O.ι F).X₁ := rfl

theorem localizationTriangleFunctor_whole (F : Sh X) (i : ℤ) :
    (DerivedCategory.homologyFunctor (Sh Y) i).obj (((localizationTriangleFunctor O f R).obj F).obj₂) =
      (relativeDegree f R i).obj F := rfl

theorem localizationTriangleFunctor_closed (F : Sh X) (i : ℤ) :
    (DerivedCategory.homologyFunctor (Sh Y) i).obj (((localizationTriangleFunctor O f R).obj F).obj₃) =
      (relativeDegree f R i).obj (openLocalization O.ι F).X₃ := rfl

end DimensionGrowth.Deligne
