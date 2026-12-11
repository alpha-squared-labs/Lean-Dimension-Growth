/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericLisseOpen
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothLocus
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! The smooth, lisse part of the ordinary-image induction. Intersect the
relative smooth open with the lisse neighbourhoods of all generic points;
the same composite and coefficient sheaf enter the induction on its complement. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]

/-- Deligne's smooth input restricted to ordinary constructibility. Only
smooth separated maps of generic fibre dimension at most n, over integral
affine parameter schemes, and lisse finite-type coefficients are tested. -/
@[expose] def SmoothLisseOrdinaryImagesThrough (n : ℕ) : Prop :=
  ∀ {X S : Scheme.{0}} [IsIntegral S] [IsAffine S] (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] (f : X ⟶ S) [Smooth f] [IsSeparated f] [QuasiCompact f]
    (F : EtaleModules.{0,0} Λ X), Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant
      Λ X.smallEtaleTopology F → topologicalKrullDim (f.fiber (genericPoint S)) ≤ n →
        HasGenericOrdinaryImages Λ (𝟙 S) f F

/-- On a reduced model with a relatively smooth open dense on the
generic fibre, smooth lisse direct images and smaller generic dimensions
suffice for the original constructible sheaf on the immersion. -/
theorem genericOrdinaryImages_of_smoothLisseTests [IsSepClosed k] [NeZero (2 : k)] {n : ℕ}
    (ih : GenericOrdinaryImagesBelow k Λ n) (test : SmoothLisseOrdinaryImagesThrough k Λ n)
    (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0) {X Y S : Scheme.{0}} [IsReduced X] [IsIntegral S] [IsAffine S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] [IsSeparated b]
    (j : X ⟶ Y) [IsImmersion j] [QuasiCompact j] (F : EtaleModules.{0,0} Λ X)
    (hc : IsConstructibleEtaleModule Λ F) (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) ≤ n)
    (O : X.Opens) [Smooth (O.ι ≫ j ≫ b)]
    (hd : Dense (Subtype.val ⁻¹' (O : Set X) : Set ((j ≫ b) ⁻¹' {genericPoint S}))) :
    HasGenericOrdinaryImages Λ b j F := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (j ≫ b ≫ s)
  have : IsNoetherian X := ⟨⟩
  obtain ⟨V,hV,loc⟩ := exists_denseOpen_lisse_of_constructible Λ F hc
  let W := O ⊓ V
  let v := X.homOfLE (show W ≤ O from inf_le_left)
  have eq : v ≫ O.ι = W.ι := Scheme.homOfLE_ι X _
  have : Smooth (W.ι ≫ j ≫ b) := by
    rw [← eq,Category.assoc]
    infer_instance
  have locW := isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset Λ V.ι loc W
    (by simpa only [Scheme.Opens.range_ι] using (show (W : Set X) ⊆ (V : Set X) from inf_le_right))
  have denseW := hd.inter_of_isOpen_left (dense_sourceOpen_genericFiber (j ≫ b) V hV)
    (O.isOpen.preimage continuous_subtypeVal)
  obtain ⟨B,nb,good⟩ := test s (W.ι ≫ j ≫ b) _ locW
    ((dimension_preimage_le W.ι (j ≫ b) _).trans dim)
  exact genericOrdinaryImages_of_denseOpen_composite k Λ ih a ann s b j F hc W dim denseW
    ((𝟙 S) ⁻¹ᵁ B) nb good

end DimensionGrowth.Fourier
