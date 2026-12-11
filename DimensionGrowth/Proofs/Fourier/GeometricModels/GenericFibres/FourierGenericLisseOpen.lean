/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericDenseOpenImages
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyConstantEtaleCover

/-! A dense open of finite type local constancy for a constructible
module on a reduced Noetherian scheme, including reducible schemes.
This supplies a single lisse input for the dense-open induction. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A constructible finite-coefficient module is lisse on one dense open
of a reduced Noetherian scheme, simultaneously at all its generic points. -/
theorem exists_denseOpen_lisse_of_constructible (Λ : Type) [CommRing Λ] [Finite Λ]
    {X : Scheme.{0}} [IsNoetherian X] [IsReduced X] (F : EtaleModules.{0,0} Λ X)
    (hc : IsConstructibleEtaleModule Λ F) :
    ∃ O : X.Opens, Dense (O : Set X) ∧ Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant
      Λ O.toScheme.smallEtaleTopology ((etaleModuleInverseImage.{0,0} Λ O.ι).obj F) := by
  classical
  let B := BigEtaleSite.containing X
  have hB : B.Contains X := BigEtaleSite.contains_containing X
  have : IsReduced (B.obj X hB).obj := ‹IsReduced X›
  have near (η : genericPoints X) : ∃ V : X.Opens, η.1 ∈ V ∧
      Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ V.toScheme.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} Λ V.ι).obj F) := by
    obtain ⟨W,w,hw,hη,loc⟩ := exists_isOpenImmersion_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule
      B (B.obj X hB) _ ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hB _).1 hc) η.2
    have : IsOpenImmersion (B.inclusion.map w) := hw
    exact ⟨_,hη,isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset Λ (B.inclusion.map w) loc
      (B.inclusion.map w).opensRange (by rw [Scheme.Opens.range_ι]; rfl)⟩
  choose V mem loc using near
  let O := ⨆ η, V η
  let u (η : genericPoints X) := X.homOfLE (le_iSup V η)
  refine ⟨O,(dense_iff_closure_eq.mpr genericPoints.closure).mono (fun x hx ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩,mem _⟩),?_⟩
  apply isLocallyConstantWith_of_etale_cover Λ (ModuleCat.isFG Λ) u
  · intro x
    obtain ⟨η,h⟩ := TopologicalSpace.Opens.mem_iSup.mp x.2
    refine ⟨η,⟨x.1,h⟩,O.ι.isOpenEmbedding.injective ?_⟩
    exact congrArg (fun a : (V η).toScheme ⟶ X ↦ a ⟨x.1,h⟩) (Scheme.homOfLE_ι X (le_iSup V η))
  · intro η
    apply Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ Λ
      ((etaleModuleInverseImageCompIso Λ (u η) O.ι).app F)
    have eq : u η ≫ O.ι = (V η).ι := Scheme.homOfLE_ι X _
    rw [eq]
    exact loc η

end DimensionGrowth.Fourier
