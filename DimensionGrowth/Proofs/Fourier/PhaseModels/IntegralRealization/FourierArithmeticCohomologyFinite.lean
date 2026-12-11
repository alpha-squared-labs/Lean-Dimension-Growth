/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteFieldCohomology
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticOrdinaryImages
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierDerivedSerreWindow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GlobalLefschetzNumberOfCtf

/-! Ordinary étale cohomology with constructible finite dyadic coefficients
on separated schemes of finite type over an odd finite field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] [NeZero (2 : k)] (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "base" => Spec (.of k)
local notation "Γ" S:arg => etaleModuleGlobalSections.{0,0} Λ S
local notation "H" S:arg n:arg => DerivedCategory.Plus.homologyFunctor S n

private def finiteModules : ObjectProperty (ModuleCat.{1} Λ) := fun M ↦ Finite M

private instance : (finiteModules Λ).IsSerreClass where
  exists_zero := ⟨ModuleCat.of Λ PUnit, ModuleCat.isZero_of_subsingleton _, inferInstanceAs (Finite PUnit)⟩
  prop_of_mono {X Y} f _ h := by
    have : Finite Y := h
    exact Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance)
  prop_of_epi {X Y} f _ h := by
    have : Finite X := h
    exact Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp inferInstance)
  prop_X₂_of_shortExact {S} h h₁ h₃ := by
    let U := forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}
    have : Finite (S.map U).X₁ := h₁
    have : Finite (S.map U).X₃ := h₃
    exact (h.map_of_exact U).exact.ab_finite

omit [Fintype k] in
/-- Finiteness on the base field together with the ordinary direct-image
theorem gives finiteness on every separated finite-type source. -/
theorem finiteType_finiteModuleCohomology_of_field (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0)
    (point : ∀ (M : A base), IsConstructibleEtaleModule Λ M → ∀ q : ℕ, Finite (((Γ base).rightDerived q).obj M))
    {X : Scheme.{0}} (p : X ⟶ base) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (F : A X) (cons : IsConstructibleEtaleModule Λ F) (n : ℕ) :
    Finite ((((Γ X).rightDerived n).obj F) : Type 1) := by
  let D := etaleModuleDirectImage.{0,0} Λ p
  let K := (DerivedCategory.Plus.singleFunctor (A X) 0).obj F
  let M := D.rightDerivedFunctorPlus.obj K
  have : K.IsGE 0 := inferInstanceAs (((DerivedCategory.Plus.singleFunctor (A X) 0).obj F).IsGE 0)
  have finite : (finiteModules Λ) ((H (ModuleCat.{1} Λ) (n:ℤ)).obj ((Γ base).rightDerivedFunctorPlus.obj M)) := by
    apply boundedBelow_rightDerived_serre (Γ base) (finiteModules Λ) M 0 n (D.isGE_rightDerivedFunctorPlus_obj K 0)
    intro i hi _ q _
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, (t:ℤ) = i := ⟨i.toNat,Int.toNat_of_nonneg hi⟩
    apply point
    exact (IsConstructibleEtaleModule (X := base) Λ).prop_of_iso ((Stacks.DerivedIndexing.rightDerivedIso D t).app F)
      (arithmeticSeparatedOrdinaryImages_dyadic k Λ a ann (𝟙 base) p F cons t)
  let e := (Stacks.DerivedIndexing.rightDerivedIso (Γ X) n).app F ≪≫
    (H (ModuleCat.{1} Λ) (n:ℤ)).mapIso ((etaleModuleDerivedGlobalSectionsCompIso.{0,0} Λ p).app K)
  exact (finiteModules Λ).prop_of_iso e.symm finite

/-- Every ordinary cohomology group of a constructible sheaf over the
original finite field is finite. The source may be singular or nonproper. -/
theorem finiteType_finiteModuleCohomology (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0)
    {X : Scheme.{0}} (p : X ⟶ base) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (F : A X) (cons : IsConstructibleEtaleModule Λ F) (n : ℕ) :
    Finite ((((Γ X).rightDerived n).obj F) : Type 1) :=
  finiteType_finiteModuleCohomology_of_field k Λ a ann (finiteField_finiteModuleCohomology k Λ) p F cons n

end DimensionGrowth.Fourier
