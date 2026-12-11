/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallCoefficientSystems

/-! Equivalences of the finite-stage categories which commute objectwise
with all extension maps act on their joint quotient of isomorphism classes. -/
public noncomputable section
open CategoryTheory
namespace DimensionGrowth.Fourier
universe u v
variable {I : Type} (C : I → Type u) [∀ i, Category.{v} (C i)] [∀ i, Small.{0} (Skeleton (C i))]
    (R : I → I → Prop) (F : ∀ {i j}, R i j → C i ⥤ C j)
local notation "A" => SmallStageQuotient C R F
local notation "cl" => smallStageClass C R F

private def stageMap (T : ∀ i, C i ⥤ C i) (sq : ∀ (i j : I) (h : R i j) (X : C i),
    Nonempty ((F h).obj ((T i).obj X) ≅ (T j).obj ((F h).obj X))) : A → A :=
  Quot.lift (fun x ↦ cl x.1 ((T x.1).obj (smallStageObjectOut C x))) (by
    rintro x y ⟨h,⟨e⟩⟩
    exact smallStageClass_eq_of_extension C R F x.1 y.1 h _ _ ⟨(sq _ _ h _).some ≪≫ (T _).mapIso e⟩)

private theorem stageMap_obj (T : ∀ i, C i ⥤ C i) (sq) (i : I) (X : C i) :
    stageMap C R F T sq (cl i X) = cl i ((T i).obj X) :=
  smallStageClass_eq_of_iso C R F i ((T i).mapIso (smallStageObjectOutIso C i X))

variable (E : ∀ i, C i ≌ C i)
    (sq : ∀ (i j : I) (h : R i j) (X : C i), Nonempty ((F h).obj ((E i).functor.obj X) ≅ (E j).functor.obj ((F h).obj X)))

/-- The stage functors and inverses descend even when compatibility with coefficient
extension is only available up to an independently chosen objectwise isomorphism. -/
def smallStageEquivalence : A ≃ A := by
  let T := fun i ↦ (E i).functor
  let G := fun i ↦ (E i).inverse
  have invsq (i j : I) (h : R i j) (Y : C i) : Nonempty ((F h).obj ((G i).obj Y) ≅ (G j).obj ((F h).obj Y)) :=
    ⟨(E j).functor.preimageIso ((sq i j h ((G i).obj Y)).some.symm ≪≫
      (F h).mapIso ((E i).counitIso.app Y) ≪≫ ((E j).counitIso.app _).symm)⟩
  refine ⟨stageMap C R F T sq,stageMap C R F G invsq,?_,?_⟩
  · intro x
    obtain ⟨i,X,rfl⟩ := smallStageClass_surjective C R F x
    rw [stageMap_obj,stageMap_obj]
    exact smallStageClass_eq_of_iso C R F i ((E i).unitIso.app X).symm
  · intro x
    obtain ⟨i,X,rfl⟩ := smallStageClass_surjective C R F x
    rw [stageMap_obj,stageMap_obj]
    exact smallStageClass_eq_of_iso C R F i ((E i).counitIso.app X)

/-- Computation on each actual finite-stage object. -/
theorem smallStageEquivalence_obj (i : I) (X : C i) :
    smallStageEquivalence C R F E sq (cl i X) = cl i ((E i).functor.obj X) := stageMap_obj C R F (fun j ↦ (E j).functor) sq i X

/-- The locus of classes admitting a representative with the given property. -/
@[expose] def smallStageProperty (P : ∀ i, ObjectProperty (C i)) (x : A) : Prop :=
  ∃ (i : I) (X : C i), cl i X = x ∧ P i X

/-- Invariance on the stages gives invariance of their image in the quotient. -/
theorem smallStageEquivalence_property_iff (P : ∀ i, ObjectProperty (C i)) [∀ i, (P i).IsClosedUnderIsomorphisms]
    (good : ∀ (i : I) (X : C i), P i ((E i).functor.obj X) ↔ P i X) (x : A) :
    smallStageProperty C R F P (smallStageEquivalence C R F E sq x) ↔ smallStageProperty C R F P x := by
  constructor
  · rintro ⟨i,Y,eq,hY⟩
    let X := (E i).inverse.obj Y
    let e := (E i).counitIso.app Y
    refine ⟨i,X,(smallStageEquivalence C R F E sq).injective ?_,(good i X).mp ((P i).prop_of_iso e.symm hY)⟩
    exact (smallStageEquivalence_obj C R F E sq i X).trans ((smallStageClass_eq_of_iso C R F i e).trans eq)
  · rintro ⟨i,X,rfl,hX⟩
    exact ⟨i,_,(smallStageEquivalence_obj C R F E sq i X).symm,(good i X).mpr hX⟩

end DimensionGrowth.Fourier
