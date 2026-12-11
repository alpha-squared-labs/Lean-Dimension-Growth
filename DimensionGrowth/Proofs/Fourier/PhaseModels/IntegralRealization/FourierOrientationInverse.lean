/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOrientationProjection
import all DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierSpaceOrientation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopDirectImageRankOne
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyFreeTensor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.KernelSupport

/-! Invertibility of the arithmetic orientation over the original affine base. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory
  isMonoidal_W_etaleModules etaleModuleInverseImageSheafPullbackMonoidal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
variable (k Λ A : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ] [CommRing A] [Algebra k A]
variable (jl : CompactificationOf (Over.mk (affineLineStructureMap k))) (unit : IsUnit (Fintype.card k : Λ))
local notation "W" => Spec (.of A)
local notation "Sh" => EtaleModules.{0,0} Λ (W)
local notation "I" => etaleModuleInverseImage.{0,0} Λ (Spec.algebraMap k A)

include unit in
/-- The iterated arithmetic orientation admits a finite locally free inverse
on the base, including over a finite coefficient ring that is not a field. -/
theorem orientation_inverse (m : ℕ) :
    ∃ N : (Sh), IsLocallyFreeEtaleModule Λ N ∧
      Nonempty (orientationTwist k Λ A jl m (𝟙_ (Sh)) ⊗ N ≅ 𝟙_ (Sh)) := by
  obtain ⟨_,D,fd,⟨dual⟩,_⟩ := exists_invertible_homology_two_derivedLowerShriek_tensorUnit k Λ unit jl
  let O := (I).obj (affineOrientation k Λ jl)
  let O' := (I).obj D
  let e : O ⊗ O' ≅ 𝟙_ (Sh) := Functor.Monoidal.μIso (I) _ _ ≪≫ (I).mapIso dual ≪≫ (Functor.Monoidal.εIso (I)).symm
  have f : IsLocallyFreeEtaleModule Λ O' := isLocallyFreeEtaleModule_inverseImage Λ _ fd
  suffices h : ∀ (M M' : (Sh)), IsLocallyFreeEtaleModule Λ M' → (M ⊗ M' ≅ 𝟙_ (Sh)) →
      ∃ N : (Sh), IsLocallyFreeEtaleModule Λ N ∧ Nonempty (orientationTwist k Λ A jl m M ⊗ N ≅ 𝟙_ (Sh)) from
    h _ _ (isLocallyFreeEtaleModule_tensorUnit Λ (W)) (λ_ _)
  induction m with
  | zero =>
    intro M M' free inv
    exact ⟨M',free,⟨by simpa only [orientationTwist] using inv⟩⟩
  | succ m ih =>
    intro M M' free inv
    rw [orientationTwist]
    exact ih (O ⊗ M) (M' ⊗ O') (isLocallyFreeEtaleModule_tensor Λ free f)
      ((α_ O M (M' ⊗ O')) ≪≫ (Iso.refl O ⊗ᵢ ((α_ M M' O').symm ≪≫ (inv ⊗ᵢ Iso.refl O') ≪≫ (λ_ O'))) ≪≫ e)

/-- The exact tensor functor appearing in the normalized square is an
autoequivalence on D⁺ of the parameter scheme. -/
theorem orientationTensor_isEquivalence (m : ℕ) :
    let L := orientationTwist k Λ A jl m (𝟙_ (Sh))
    let ex := isExactTensorRight_of_isLocallyFreeEtaleModule
      (orientationTwist_locallyFree k Λ A jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (W)))
    (etaleModuleDerivedTensorRight Λ L ex).IsEquivalence := by
  dsimp only
  obtain ⟨D,fd,⟨e⟩⟩ := orientation_inverse k Λ A jl unit m
  let h := isExactTensorRight_of_isLocallyFreeEtaleModule
    (orientationTwist_locallyFree k Λ A jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (W)))
  let h' := isExactTensorRight_of_isLocallyFreeEtaleModule fd
  exact Functor.IsEquivalence.mk' (etaleModuleDerivedTensorRight Λ D h')
    (etaleModuleDerivedTensorRightTensorIso Λ h h' ≪≫ etaleModuleDerivedTensorRightUnitIso Λ e _).symm
    (etaleModuleDerivedTensorRightTensorIso Λ h' h ≪≫ etaleModuleDerivedTensorRightUnitIso Λ ((β_ _ _) ≪≫ e) _)

end DimensionGrowth.Fourier
