/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierShriekGeneratorExtFinite
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallBoundedConstructible
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallCoefficientSystems
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionRationalSystems
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticConstructibleHom
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticCohomologyFinite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.CompactSupportFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldSheaves
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor

/-! Finiteness of the ordinary cohomology and morphisms over the
algebraically closed ground field itself, and smallness of its rational
coefficient category. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Ω : Type) [Field Ω] [IsAlgClosed Ω] (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "base" => Spec (.of Ω)
local notation "A" X:arg => EtaleModules.{0,0} Λ X
local notation "Γ" X:arg => etaleModuleGlobalSections.{0,0} Λ X

private theorem geometricPoint_finiteModuleCohomology (M : A base) (h : IsConstructibleEtaleModule Λ M) (n : ℕ) :
    Finite (((Γ base).rightDerived n).obj M) := by
  have : (Γ base).IsEquivalence := isEquivalence_globalSections_of_isSepClosed Ω (ModuleCat.{1} Λ)
  cases n with
  | zero =>
    have := module_finite_etaleModuleGlobalSections_of_isConstructibleEtaleModule Λ Ω M h
    have : Finite ((Γ base).obj M) := Module.finite_of_finite Λ
    exact Finite.of_equiv ↑((Γ base).obj M) (((Γ base).rightDerivedZeroIsoSelf).app M).toLinearEquiv.toEquiv.symm
  | succ n =>
    have := ModuleCat.subsingleton_of_isZero (Functor.isZero_rightDerived_of_exact (Γ base) M (n+1) n.succ_pos)
    exact Finite.of_subsingleton

variable [NeZero (2:Ω)]

/-- On a separated finite-type scheme over the algebraic closure,
ordinary cohomology of every constructible finite dyadic sheaf is finite. -/
theorem geometric_finiteTypeModuleCohomology (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0)
    {X : Scheme.{0}} (p : X ⟶ base) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (M : A X) (cons : IsConstructibleEtaleModule Λ M) (n : ℕ) :
    Finite (((Γ X).rightDerived n).obj M) :=
  finiteType_finiteModuleCohomology_of_field Ω Λ a ann (geometricPoint_finiteModuleCohomology Ω Λ) p M cons n

/-- Geometric Ext finiteness in every degree for pairs of constructible sheaves. -/
theorem geometric_finiteConstructibleExt (m a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) :
    HasFiniteConstructibleExt Ω m Λ :=
  hasFiniteConstructibleExt_of_finiteTypeCohomology Λ Ω m (fun p _ _ _ M h q ↦
    geometric_finiteTypeModuleCohomology Ω Λ a ann p M h q)

/-- Finite Hom for two arbitrary bounded geometric complexes. -/
theorem geometric_finiteBoundedConstructibleHom (m a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0)
    (X Y : (vectorBoundedConstructible Ω m Λ).FullSubcategory) : Finite (X ⟶ Y) :=
  finiteHom_boundedConstructible_of_sheafExt Ω m Λ (geometric_finiteConstructibleExt Ω Λ m a ann) X Y

/-- The derived integral towers and their rational localization over the geometric
affine space have a small model, for each finite coefficient field. -/
theorem geometric_essentiallySmall_rationalSystems (m : ℕ) (E : IntermediateField ℚ_[2] (PadicAlgCl 2))
    [FiniteDimensional ℚ_[2] E] : EssentiallySmall.{0} (extensionRationalSystems Ω m E) := by
  have (n : ℕ) : EssentiallySmall.{0} (vectorBoundedConstructible Ω m (extensionIntegerLevel E n)).FullSubcategory :=
    essentiallySmall_boundedConstructible_of_sheafExt Ω m _
      (geometric_finiteConstructibleExt Ω _ m (n+1) (extensionIntegerLevel_twoPow_zero E n))
  have := essentiallySmall_coefficientSystems (extensionLatticeRestrict Ω m E)
  let L := extensionBoundedLattices Ω m E
  have : EssentiallySmall.{0} L.FullSubcategory := essentiallySmall_of_fully_faithful L.ι
  exact essentiallySmall_binaryLocalization L.FullSubcategory

end DimensionGrowth.Fourier
