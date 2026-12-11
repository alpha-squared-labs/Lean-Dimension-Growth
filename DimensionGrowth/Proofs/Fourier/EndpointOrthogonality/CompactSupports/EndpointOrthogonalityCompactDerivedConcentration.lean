/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactDegreeOneLocalization
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! A right derived functor on a sheaf in degree zero, with only one surviving
classical higher direct image, is the corresponding single bounded-below object. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] (X : C)
local notation "Y" => F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)

/-- An injective resolution supported in nonnegative degrees also computes the
bounded-below right derived image after applying the coefficient functor. -/
theorem boundedRightDerived_nonnegative : (Y).IsGE 0 := by
  let I := injectiveResolution X
  let J : CochainComplex.Plus (InjectiveObject C) :=
    ⟨HomologicalComplex.liftObjectProperty _ I.cochainComplex (fun i ↦ inferInstance),0,
      (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι C) _).1
        (inferInstanceAs (I.cochainComplex.IsStrictlyGE 0))⟩
  let B := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
  let S : CochainComplex.Plus C := ⟨(CochainComplex.singleFunctor C 0).obj X,0,inferInstance⟩
  let a : S ⟶ B := ObjectProperty.homMk I.ι'
  have : IsIso (DerivedCategory.Plus.Q.map a) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso C) a
      ((CochainComplex.Plus.quasiIso_iff C a).mpr (inferInstanceAs (QuasiIso I.ι')))
  let e : (Y) ≅ DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj B) :=
    F.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map a)) ≪≫
      (asIso (F.rightDerivedFunctorPlusUnit.app B)).symm
  have : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex) 0 :=
    inferInstanceAs (HomologicalComplex.IsStrictlySupported _ (ComplexShape.embeddingUpIntGE 0))
  have : (DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj B))).IsGE 0 :=
    inferInstanceAs ((DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex)).IsGE 0)
  exact (DerivedCategory.Plus.isGE_ι_obj_iff _ _).mp
    (DerivedCategory.TStructure.t.isGE_of_iso (DerivedCategory.Plus.ι.mapIso e.symm) 0)

/-- Concentration of the actual bounded derived object when all classical right
derived groups except the indicated degree vanish. -/
def boundedRightDerived_single (n : ℕ) {G : D} (top : (F.rightDerived n).obj X ≅ G)
    (off : ∀ d : ℕ, d ≠ n → IsZero ((F.rightDerived d).obj X)) :
    (Y) ≅ (DerivedCategory.Plus.singleFunctor D n).obj G := by
  let V := DerivedCategory.Plus.ι.obj (Y)
  have h (i : ℤ) (hi : i ≠ (n : ℤ)) : IsZero ((DerivedCategory.homologyFunctor D i).obj V) := by
    cases i with
    | negSucc d =>
      have := boundedRightDerived_nonnegative F X
      exact DerivedCategory.Plus.isZero_homology_of_isGE (Y) 0 _ (by omega)
    | ofNat d =>
      exact (off d (fun w ↦ hi (congrArg (fun x : ℕ ↦ (x : ℤ)) w))).of_iso (Deligne.boundedRightDerivedIso F X d)
  have : V.IsGE n := (DerivedCategory.isGE_iff V _).mpr (fun i hi ↦ h i hi.ne)
  have : V.IsLE n := (DerivedCategory.isLE_iff V _).mpr (fun i hi ↦ h i hi.ne')
  let ex := V.exists_iso_singleFunctor_obj_of_isGE_of_isLE (n : ℤ)
  let b := ex.choose_spec.some
  let β := (DerivedCategory.homologyFunctor D n).mapIso b ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso D n).app ex.choose
  let e := b ≪≫ (DerivedCategory.singleFunctor D n).mapIso
    (β.symm ≪≫ Deligne.boundedRightDerivedIso F X n ≪≫ top)
  exact DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    (e ≪≫ ((DerivedCategory.Plus.singleFunctorιIso D n).app G).symm)

end DimensionGrowth.EndpointOrthogonality
