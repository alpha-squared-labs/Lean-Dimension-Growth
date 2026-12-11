/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeFiniteBoundary

/-! Naturality on arrows of the comparison between bounded-below derived
cohomology and the classical higher direct image, using the comparison of
injective resolutions. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
local notation "I" z:arg => injectiveResolution z
local notation "R" => F.rightDerivedFunctorPlus
local notation "Q" => DerivedCategory.Plus.Q
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor D i
local notation "e" => ComplexShape.embeddingUpNat
local notation "FC" => F.mapCochainComplexPlus
local notation "FM" c:arg => F.mapHomologicalComplex c
local notation "NatShape" => ComplexShape.up ℕ
local notation "IntShape" => ComplexShape.up ℤ

private def injPlus (X : C) : CochainComplex.Plus (InjectiveObject C) :=
  ⟨HomologicalComplex.liftObjectProperty _ (I X).cochainComplex (fun _ ↦ inferInstance),0,
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C) _).1
      (inferInstanceAs ((I X).cochainComplex.IsStrictlyGE 0))⟩

local notation "B" z:arg => (InjectiveObject.ι C).mapCochainComplexPlus.obj (injPlus z)
private def singleToInj (X : C) :
    (⟨(CochainComplex.singleFunctor C 0).obj X,0,inferInstance⟩ : CochainComplex.Plus C) ⟶ B X :=
  ObjectProperty.homMk (I X).ι'

private instance (X : C) : IsIso ((Q).map (singleToInj X)) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso C) _
    ((CochainComplex.Plus.quasiIso_iff C _).mpr (inferInstanceAs (QuasiIso (I X).ι')))

/-- The usual cohomology comparison identifies the full arrow, so it
transports kernels, epimorphisms, and connecting-map vanishing tests. -/
@[no_expose] def boundedRightDerivedArrow {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    Arrow.mk ((DerivedCategory.Plus.singleFunctor C 0 ⋙ R ⋙ H n).map f) ≅
      Arrow.mk ((F.rightDerived n).map f) := by
  let a : (I X).Hom (I Y) f := ⟨InjectiveResolution.desc f (I Y) (I X),
    by simp⟩
  let b : B X ⟶ B Y := ObjectProperty.homMk a.hom'
  let m := (DerivedCategory.Plus.singleFunctor C 0).map f
  let c : Arrow.mk m ≅ Arrow.mk ((Q).map b) := Arrow.isoMk (asIso ((Q).map (singleToInj X)))
    (asIso ((Q).map (singleToInj Y))) (by
      change (DerivedCategory.Plus.Q (C := C)).map (singleToInj X) ≫ (Q).map b =
        (DerivedCategory.Plus.Q (C := C)).map _ ≫ (Q).map (singleToInj Y)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (Q).map (ObjectProperty.hom_ext _ a.ι'_comp_hom'))
  let d : Arrow.mk ((R).map ((Q).map b)) ≅ Arrow.mk ((Q).map ((FC).map b)) :=
    (Arrow.isoMk' ((Q).map ((FC).map b)) ((R).map ((Q).map b))
      (asIso (F.rightDerivedFunctorPlusUnit.app (B X)))
      (asIso (F.rightDerivedFunctorPlusUnit.app (B Y)))
      (F.rightDerivedFunctorPlusUnit.naturality b).symm).symm
  let h := DerivedCategory.homologyFunctorFactors D (n : ℤ)
  let m' := (FM IntShape).map a.hom'
  let c₁ : Arrow.mk ((H n).map ((Q).map ((FC).map b))) ≅ Arrow.mk (homologyMap m' (n : ℤ)) :=
    Arrow.isoMk (h.app _) (h.app _) (h.hom.naturality m').symm
  let v := (FM NatShape).map a.hom
  let z : Arrow.mk m' ≅ Arrow.mk (extendMap v (e)) :=
    Arrow.isoMk (mapExtendIso F _ (e)) (mapExtendIso F _ (e)) (mapExtendIso_hom_naturality F (e) a.hom).symm
  let c₂ : Arrow.mk (homologyMap (extendMap v (e)) (n : ℤ)) ≅ Arrow.mk (homologyMap v n) :=
    Arrow.isoMk (extendHomologyIso _ (e) (j := n) rfl) (extendHomologyIso _ (e) (j := n) rfl)
      (extendHomologyIso_hom_naturality v (e) rfl).symm
  let c₃ : Arrow.mk ((F.rightDerived n).map f) ≅ Arrow.mk (homologyMap v n) :=
    Arrow.isoMk ((I X).isoRightDerivedObj F n) ((I Y).isoRightDerivedObj F n)
      (InjectiveResolution.isoRightDerivedObj_hom_naturality f _ _ a.hom
        (InjectiveResolution.desc_commutes_zero f _ _) F n).symm
  exact (H n).mapArrow.mapIso ((R).mapArrow.mapIso c ≪≫ d) ≪≫ c₁ ≪≫
    (homologyFunctor D IntShape (n : ℤ)).mapArrow.mapIso z ≪≫ c₂ ≪≫ c₃.symm

end DimensionGrowth.EndpointOrthogonality
