/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLinearGenericStalk
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericRadicialLisse
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularCoverPermutationSheaf
import all DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualExact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantExtensions
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! Kernels of geometric deck weights over the small residue field, on the
original étale site and at its actual geometric stalks. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U : Scheme.{0}} (S : Type) [Field S]
local notation "M" => ModuleCat.{0} S
local notation "M₁" => ModuleCat.{1} S
local notation "J" => U.smallEtaleTopology
local notation "up" => sheafCompose (J) (ModuleCat.uliftFunctor.{1,0} S)
local notation "prop" => ftlcProperty U S
local notation "small" => Sheaf (J) (M)
private instance weightKernelUpAdditive : (up).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
private instance weightKernelLiftLimit : PreservesLimitsOfShape WalkingParallelPair (up) := by
  let a := sheafToPresheaf (J) (M₁)
  let b := sheafToPresheaf (J) (M)
  let f := (Functor.whiskeringRight U.Etaleᵒᵖ (M) (M₁)).obj (ModuleCat.uliftFunctor.{1,0} S)
  let eq : (up) ⋙ a ≅ b ⋙ f := NatIso.ofComponents (fun _ ↦ Iso.refl _)
  have : PreservesLimitsOfShape WalkingParallelPair ((up) ⋙ a) := preservesLimitsOfShape_of_natIso eq.symm
  exact preservesLimitsOfShape_of_reflects_of_preserves (up) a

theorem liftedLisse_kernel {A B : small} (f : A ⟶ B)
    (hA : (prop) (liftedResidualSystem A)) (hB : (prop) (liftedResidualSystem B)) :
    (prop) (liftedResidualSystem (kernel f)) := by
  have : (prop).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} (J) S
  exact (prop).prop_of_iso (PreservesKernel.iso (up) f).symm ((prop).prop_kernel _ hA hB)

variable (x : GeometricPoint U)
local notation "pt" => Scheme.pointSmallEtale x.hom
local notation "st" => (pt).sheafFiber (A := M)
private instance weightKernelStalkAdditive : (st).Additive := (st).additive_of_preserves_binary_products

/-- Computing the kernel on the original small site commutes with evaluating
at its geometric point. The comparison is induced by the actual kernel inclusion. -/
@[expose] def geometricKernelStalk {A B : small} (f : A ⟶ B) :
    (st).obj (kernel f) ≃ₗ[S] ((st).map f).hom.ker :=
  (PreservesKernel.iso (st) f ≪≫ ModuleCat.kernelIsoKer ((st).map f)).toLinearEquiv

theorem geometricKernelStalk_val {A B : small} (f : A ⟶ B) (v : (st).obj (kernel f)) :
    (geometricKernelStalk S x f v).val = (st).map (kernel.ι f) v := by
  have eq : (PreservesKernel.iso (st) f).hom ≫ (ModuleCat.kernelIsoKer ((st).map f)).hom ≫
      ModuleCat.ofHom ((st).map f).hom.ker.subtype = (st).map (kernel.ι f) := by
    rw [ModuleCat.kernelIsoKer_hom_ker_subtype,PreservesKernel.iso_hom,kernelComparison_comp_ι]
  exact ConcreteCategory.congr_hom eq v

/-- The genuine small finite direct image of the constant line has finite-type
locally constant coefficients in the universe used by the residual dictionary. -/
theorem finiteEtaleConstantDirect_lisse {Y : Scheme.{0}} (q : Y ⟶ U) [IsFinite q] [Etale q] :
    (prop) (liftedResidualSystem ((etaleModuleDirectImage q S).obj
      ((constantSheaf Y.smallEtaleTopology (M)).obj (ModuleCat.of S S)))) := by
  let c := (ModuleCat.uliftFunctor.{1,0} S).obj (ModuleCat.of S S)
  have : Y.smallEtaleTopology.PreservesSheafification (ModuleCat.uliftFunctor.{1,0} S) :=
    EtaleSiteComparison.smallEtaleModuleLiftPreservesSheafification S Y
  let α := (constantCommuteCompose Y.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} S)).app (ModuleCat.of S S)
  let push := Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} S q
  have fg : Module.Finite S c := Module.Finite.equiv ULift.moduleEquiv.symm
  have lc := isFiniteTypeLocallyConstant_constantSheaf Y.smallEtaleTopology c fg
  have result := isFiniteTypeLocallyConstant_finiteEtalePushforward_modules.{0,0,0} q S _ lc
  exact isFiniteTypeLocallyConstant_congr _ S (push.mapIso α).symm result
end DimensionGrowth.Fourier
