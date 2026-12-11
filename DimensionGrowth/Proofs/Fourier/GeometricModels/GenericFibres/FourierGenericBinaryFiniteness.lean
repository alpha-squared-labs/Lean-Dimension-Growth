/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericCurveFiniteness
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSeparatedImages
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothCoordinates
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformFiniteStalks

/-! Generic ordinary constructibility for binary coefficients by induction
on fibre dimension. The one-dimensional factor comes from the completed
generic curve case. The other factor has smaller relative dimension. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
local notation "Λ" => ZMod 2
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f

private theorem pureSmooth_binary_step {n : ℕ} (ih : GenericOrdinaryImagesBelow k (Λ) n) :
    PureSmoothConstantImagesThrough k 2 n := by
  intro X S _ _ _ r d pos le s _ _ f _ _ _ _
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have : Smooth s := SmoothOfRelativeDimension.smooth d s
  have : Smooth f := SmoothOfRelativeDimension.smooth (r+1) f
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  obtain ⟨O,aff,ne,g,pure,dom,fac⟩ := exists_dominant_smoothCoordinate r f
  let L := 𝔸(ULift (Fin 1); S)
  let π := L ↘ S
  have : Nonempty O.toScheme := ne.to_subtype
  have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  have : IsAffine O.toScheme := aff
  have : Smooth g := SmoothOfRelativeDimension.smooth r g
  have : TopologicalSpace.NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact O.ι := quasiCompact_of_noetherianSpace_source O.ι
  have : QuasiCompact g := quasiCompact_of_noetherianSpace_source g
  let F := unitSheaf (X := X) 2
  have c : IsConstructibleEtaleModule (Λ) F := by
    apply isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant
    exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ _
      (by rw [ModuleCat.isFG_iff]; exact Module.Finite.of_finite)
  let G := (I O.ι).obj F
  have cg := isConstructibleEtaleModule_etaleModuleInverseImage (Λ) O.ι F c
  have dim := (topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension (r+1) f (genericPoint S)).trans
    (show (↑(r+1 : ℕ) : WithBot ℕ∞) ≤ n by exact_mod_cast le)
  have small := (topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension r g (genericPoint L)).trans_lt
    (show (r : WithBot ℕ∞) < n by exact_mod_cast Nat.lt_of_succ_le le)
  have curve := (topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension 1 π (genericPoint S)).trans_lt
    (show (↑(1 : ℕ) : WithBot ℕ∞) < (↑(2 : ℕ) : WithBot ℕ∞) by decide)
  obtain ⟨V,dense,good⟩ := genericCompositeImages_on_denseSourceOpen k (Λ) ih
    (genericOrdinaryImagesBelow_two k) 1 (by decide) s π g G cg small curve
  change g ≫ π = O.ι ≫ f at fac
  rw [fac] at good
  apply genericSeparatedImages_of_denseOpen_composite k (Λ) ih 1 (by decide) s f F c O dim
    (dense_sourceOpen_genericFiber f O (O.isOpen.dense ne))
  have : IsLocallyNoetherian O.toScheme := LocallyOfFiniteType.isLocallyNoetherian O.ι
  have : SmoothOfRelativeDimension (r+1) (O.ι ≫ f) := SmoothOfRelativeDimension.etale_comp _ _ _
  apply genericSeparatedImages_of_denseOpen_composite k (Λ) ih 1 (by decide) s (O.ι ≫ f) G cg V
    ((topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension (r+1) (O.ι ≫ f) _).trans (by exact_mod_cast le))
    (dense_sourceOpen_genericFiber _ V dense)
  exact good

/-- Over an algebraically closed field of characteristic different from
two, for arbitrary finite-type integral bases and targets of finite type
over them, all ordinary direct images of an immersed constructible binary
sheaf are constructible over a single nonempty open of the base. -/
theorem genericOrdinaryImagesBelow_binary (n : ℕ) : GenericOrdinaryImagesBelow k (Λ) (n+1) := by
  induction n with
  | zero => exact genericOrdinaryImagesBelow_one k (Λ)
  | succ n ih =>
    exact genericOrdinaryImagesBelow_of_smoothLisse k (Λ) 1 (by decide)
      (smoothLisseOrdinaryImages_of_connectedConstant k 2
        (smoothConnectedConstantImagesThrough_of_pure k 2 (pureSmooth_binary_step k ih)))

end DimensionGrowth.Fourier
