/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierBaseChangeResolution
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleBaseChangeMap
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleMatePlusProperBaseChange

/-! Comparison of the base change maps used by horizontal pasting and by
bounded-below étale base change. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false

private theorem commonTarget {T : Type*} {C : Type*} [Category* C] (D : T → C)
    {x y : T} {A B : C} (u : ∀ t, t = x → (A ≅ D t)) (v : ∀ t, t = y → (B ≅ D t))
    (w : x = y) : (u x rfl).hom ≫ (v x w).inv = (u y w.symm).hom ≫ (v y rfl).inv := by
  subst y
  rfl

/-- The two étale base change conventions have the same underived arrow:
the two pastings of direct images differ only in the chosen name of the
composite. -/
theorem baseChangeGeneral_eq (Λ : Type) [CommRing Λ] {X Y X' Y' : Scheme.{0}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (v : X' ⟶ X) (i : X' ⟶ Y') (w : v ≫ f = i ≫ g) :
    etaleModuleBaseChangeGeneral.{0,0} Λ f g v i w = etaleModuleBaseChange.{0,0} Λ f i g v w.symm := by
  rw [etaleModuleBaseChange_eq_mateEquiv_symm]
  apply congrArg (mateEquiv (etaleModuleInverseImageAdj.{0,0} Λ v) (etaleModuleInverseImageAdj.{0,0} Λ g)).symm
  apply congrArg (TwoSquare.mk _ _ _ _)
  exact commonTarget (fun t : X' ⟶ Y => etaleModuleDirectImage.{0,0} Λ t)
    (etaleModuleDirectImageComp.{0,0} Λ v f) (etaleModuleDirectImageComp.{0,0} Λ i g) w

private theorem comparisonUnit {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
    (F : C ⥤ D) (Q : D ⥤ H) (U : C ⥤ E) (R : E ⥤ H) (η : F ⋙ Q ⟶ U ⋙ R)
    {A B : C} {T : D} (x : T ⟶ F.obj A) (t : A ⟶ B) [IsIso (U.map t)] [IsIso (η.app B)]
    (hx : IsIso (Q.map (x ≫ F.map t))) : IsIso (Q.map x ≫ η.app A) := by
  have natural := η.naturality t
  simp only [Functor.comp_map] at natural
  have e : (Q.map x ≫ η.app A) ≫ R.map (U.map t) = Q.map (x ≫ F.map t) ≫ η.app B := by
    rw [Category.assoc, ← natural, Functor.map_comp, Category.assoc]
  have : IsIso ((Q.map x ≫ η.app A) ≫ R.map (U.map t)) := by
    rw [e]
    exact IsIso.comp_isIso' hx inferInstance
  exact IsIso.of_isIso_comp_right _ (R.map (U.map t))

/-- Test the horizontally pasted base change map by the same complex that
computes the D⁺ comparison, using a K-injective resolution of the pullback. -/
theorem generalBaseChange_atResolution (Λ : Type) [CommRing Λ] {X Y X' Y' : Scheme.{0}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (v : X' ⟶ X) (i : X' ⟶ Y') (w : v ≫ f = i ≫ g)
    (I : CochainComplex (EtaleModules.{0,0} Λ X) ℤ) (hI : I.IsKInjective)
    (L : CochainComplex (EtaleModules.{0,0} Λ X') ℤ) (hL : L.IsKInjective)
    (t : ((etaleModuleInverseImage.{0,0} Λ v).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ L)
    (ht : QuasiIso t)
    (α : etaleModuleDirectImage.{0,0} Λ f ⋙ etaleModuleInverseImage.{0,0} Λ g ⟶
      etaleModuleInverseImage.{0,0} Λ v ⋙ etaleModuleDirectImage.{0,0} Λ i)
    (hα : α = etaleModuleBaseChange.{0,0} Λ f i g v w.symm)
    (h : IsIso (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I ≫
      ((etaleModuleDirectImage.{0,0} Λ i).mapHomologicalComplex (ComplexShape.up ℤ)).map t))) :
    IsIso ((etaleModuleDerivedBaseChangeGeneral.{0,0} Λ f g v i w).app (DerivedCategory.Q.obj I)) := by
  apply (isIso_etaleModuleDerivedBaseChange_app_Q_iff.{0,0} Λ f g v i w I).2
  have hβ : etaleModuleBaseChangeGeneral.{0,0} Λ f g v i w = α := (baseChangeGeneral_eq Λ f g v i w).trans hα.symm
  rw [hβ]
  have := isIso_etaleModuleDerivedDirectImageUnboundedUnit_app.{0,0} Λ i L hL
  exact comparisonUnit _ DerivedCategory.Q DerivedCategory.Q _ (etaleModuleDerivedDirectImageUnboundedUnit.{0,0} Λ i)
    ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I) t h

end DimensionGrowth.Fourier
