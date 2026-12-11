/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierBaseChangeConventions
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleDerivedBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleDerivedBaseChangeUnboundedResolution

/-! Reading bounded-below étale base change in the ambient derived category. -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
attribute [local instance 10000] CategoryTheory.Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms
set_option autoImplicit false

private theorem resolveBounded {A : Type*} [Category A] [Abelian A] [EnoughInjectives A]
    (C : CochainComplex.Plus A) :
    ∃ (I : CochainComplex.Plus A) (_ : ∀ n, Injective (I.obj.X n)) (_ : I.obj.IsKInjective)
      (i : C ⟶ I), QuasiIso i.hom := by
  obtain ⟨n, hn⟩ := C.property
  obtain ⟨L, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective C n
  let I := (InjectiveObject.ι A).mapCochainComplexPlus.obj L
  have hI : ∀ m, Injective (I.obj.X m) := fun m => (L.obj.X m).property
  obtain ⟨b, _⟩ := I.property
  exact ⟨I, hI, CochainComplex.isKInjective_of_injective _ b, i, hi⟩

variable (Λ : Type) [CommRing Λ] {X Y X' Y' : Scheme.{0}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (v : X' ⟶ X) (i : X' ⟶ Y') (w : v ≫ f = i ≫ g)
    (h : ∀ K, IsIso ((etaleModuleDerivedBaseChange.{0,0} Λ f i g v w.symm).app K))
    (E : DerivedCategory (EtaleModules.{0,0} Λ X)) (n : ℤ) (hE : E.IsGE n)

include h hE in
private theorem baseChangePair :
    IsIso ((etaleModuleDerivedBaseChangeUnbounded.{0,0} Λ f g v i w).app E) ∧
    IsIso ((etaleModuleDerivedBaseChangeGeneral.{0,0} Λ f g v i w).app E) := by
  have := etaleModules_enoughInjectives.{0,0} Λ X
  have := etaleModules_enoughInjectives.{0,0} Λ X'
  obtain ⟨C, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE E n
  obtain ⟨I, hI, hIK, u, hu⟩ := resolveBounded
    (⟨C, n, inferInstance⟩ : CochainComplex.Plus (EtaleModules.{0,0} Λ X))
  have : QuasiIso u.hom := hu
  let e' : DerivedCategory.Q.obj I.obj ≅ E := (asIso (DerivedCategory.Q.map u.hom)).symm ≪≫ e.symm
  obtain ⟨L, hL, hLK, t, ht⟩ := resolveBounded ((etaleModuleInverseImage.{0,0} Λ v).mapCochainComplexPlus.obj I)
  obtain ⟨α, hα⟩ : ∃ α, α = etaleModuleBaseChange.{0,0} Λ f i g v w.symm := ⟨_, rfl⟩
  have hc : IsIso (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.obj ≫
      ((etaleModuleDirectImage.{0,0} Λ i).mapHomologicalComplex (ComplexShape.up ℤ)).map t.hom)) := by
    apply resolutionComparison_of_baseChange (etaleModuleDirectImage.{0,0} Λ f) (etaleModuleDirectImage.{0,0} Λ i)
      (etaleModuleInverseImage.{0,0} Λ g) (etaleModuleInverseImage.{0,0} Λ v) α I L t ht
    subst α
    exact h _
  constructor
  · exact (NatTrans.isIso_app_iff_of_iso _ e').1
      (isIso_etaleModuleDerivedBaseChangeUnbounded_app_of_isIso_Q_map.{0,0} Λ f g v i w α hα I.obj hIK L.obj hLK t.hom ht hc)
  · exact (NatTrans.isIso_app_iff_of_iso _ e').1
      (generalBaseChange_atResolution Λ f g v i w I.obj hIK L.obj hLK t.hom ht α hα hc)

include h hE in
/-- The canonical ambient base change is invertible at bounded below complexes
whenever the D⁺ comparison of the same square is invertible. -/
theorem isIso_unboundedBaseChange_of_plus :
    IsIso ((etaleModuleDerivedBaseChangeUnbounded.{0,0} Λ f g v i w).app E) :=
  (baseChangePair Λ f g v i w h E n hE).1

include h hE in
/-- The horizontally composable base change map in the ambient category
satisfies the same bounded below criterion. -/
theorem isIso_generalBaseChange_of_plus :
    IsIso ((etaleModuleDerivedBaseChangeGeneral.{0,0} Λ f g v i w).app E) :=
  (baseChangePair Λ f g v i w h E n hE).2

end DimensionGrowth.Fourier
