/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSourceComponents
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothLisseTests
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.CompositeFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.NormalizationRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing

/-! For prime-field coefficients the smooth direct-image test only needs
the rank-one constant sheaf on connected smooth sources. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Smooth rank-one constant tests on connected sources through a fixed
generic fibre dimension. -/
@[expose] def SmoothConnectedConstantImagesThrough (n : ℕ) : Prop :=
  ∀ {X S : Scheme.{0}} [ConnectedSpace X] [IsIntegral S] [IsAffine S] (s : S ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] (f : X ⟶ S) [Smooth f] [IsSeparated f] [QuasiCompact f],
    topologicalKrullDim (f.fiber (genericPoint S)) ≤ n →
      HasGenericOrdinaryImages (ZMod ℓ) (𝟙 S) f (unitSheaf (X := X) ℓ)

/-- Component descent followed by a prime-to-ℓ finite étale cover and a
constant filtration reduces every smooth lisse test to a rank-one
constant test, over the same field and within the original dimension. -/
theorem smoothLisseOrdinaryImages_of_connectedConstant {n : ℕ}
    (test : SmoothConnectedConstantImagesThrough k ℓ n) : SmoothLisseOrdinaryImagesThrough k (ZMod ℓ) n := by
  intro X S _ _ s _ _ f _ _ _ L loc dim
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : IsNoetherian S := ⟨⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  apply hasGenericOrdinaryImages_of_sourceComponents (ZMod ℓ) (𝟙 S) f L
  intro O conn _
  apply hasGenericOrdinaryImages_lisse_of_primeToCovers ℓ (𝟙 S) (O.ι ≫ f) _
    (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom O.ι _ L loc)
  intro T v _ _ _ r _ _
  have : TopologicalSpace.NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact O.ι := quasiCompact_of_noetherianSpace_source O.ι
  apply test s (v ≫ O.ι ≫ f)
  rw [← Category.assoc]
  let u := fiberMapOfSourceHom (v ≫ O.ι) f (genericPoint S)
  have : LocallyQuasiFinite u := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (fiberMapOfSourceHom_isPullback (v ≫ O.ι) f _).flip (inferInstanceAs (LocallyQuasiFinite (v ≫ O.ι)))
  exact (topologicalKrullDim_le_of_locallyQuasiFinite u).trans dim

end DimensionGrowth.Fourier
