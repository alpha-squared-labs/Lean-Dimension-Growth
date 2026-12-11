/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioOriginalPhaseStalk
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffinePhaseTwist
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseRelativeKunneth

/-! Degreewise compact direct images of the original additive phase on the
two ramified ratio charts for the binary cubic and the regular six-variable pencil.
The coefficient carried by the original source may include its Kummer sign. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Stacks.ArtinSchreier
  Stacks.EtaleCohomology Polynomial
namespace DimensionGrowth
open DimensionGrowth.Fourier PhasePair
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type} [Field k] [Fintype k] [Field K] (U κ : K) (c : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "rho" => AdjoinRoot.root (Polynomial.X^2-(Polynomial.X-Polynomial.C (ratioTorusCoefficient U c)))
local notation "w" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) * (rho)
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom φ))
local notation "g" => Spec.algebraMap (R) (S)
variable [Algebra k (LaurentPolynomial K)] {A D : Type} [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    (α : A →ₐ[k] D) (β : ratioTorusSource U c →ₐ[k] D) (f : Spec (.of A) ⟶ Spec (.of (LaurentPolynomial K)))
    [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (sq : IsPullback (sp α) (sp β) f (Spec.algebraMap (LaurentPolynomial K) (ratioTorusSource U c)))
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "I" t:arg => etaleModuleInverseImage.{0,0} Λ t
local notation "L" t:arg => affineFourierPhase k Λ ψ B o t
variable (G : EtaleModules.{0,0} Λ (Spec (.of A))) (r : A)

/-- On the actual ratio base change of an affine torus family, its phase
is pulled back before adding the term −κρ. For any finite coefficient
ring this identifies the whole relative cohomology sheaf in every degree. -/
def ratioActualRelativeCompactIso (i : ℤ) :
    relativeCompactCohomology Λ (sp β) (j.baseChange sq)
        (((I (sp α)).obj G) ⊗ (L (α r + β (w)))) i ≅
      ((I (g)).obj (relativeCompactCohomology Λ f j (G ⊗ L r) i)) ⊗ (L (w)) := by
  let F := (I (sp α)).obj G
  let H := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} (sp β) (j.baseChange sq) Λ ⋙
    DerivedCategory.Plus.homologyFunctor _ i
  let e := (affineFourierPhase_add k Λ ψ B o (α r) (β (w))).some.symm ≪≫
    ((affineFourierPhase_pullback k Λ ψ B o α r).symm ⊗ᵢ (affineFourierPhase_pullback k Λ ψ B o β (w)).symm)
  let split := (Iso.refl F ⊗ᵢ e) ≪≫ (α_ _ _ _).symm ≪≫
    ((etaleModuleInverseImageTensorIso Λ (sp α) G (L r)).symm ⊗ᵢ Iso.refl _)
  have free : IsLocallyFreeEtaleModule Λ (L (w)) := isLocallyFreeEtaleModule_inverseImage Λ _ (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)
  exact H.mapIso split ≪≫ relativeCompactExteriorIso Λ j sq (G ⊗ L r) (L (w)) free i

/-- A zero cohomology sheaf on the original torus gives a zero relative
image of the actual twisted coefficient on either ratio chart. -/
theorem ratioActualRelativeCompact_zero (i : ℤ)
    (hi : IsZero (relativeCompactCohomology Λ f j (G ⊗ L r) i)) :
    IsZero (relativeCompactCohomology Λ (sp β) (j.baseChange sq)
      (((I (sp α)).obj G) ⊗ (L (α r + β (w)))) i) := by
  have free : IsLocallyFreeEtaleModule Λ (L (w)) := isLocallyFreeEtaleModule_inverseImage Λ _ (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)
  have := (additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith (L (w)) free).1
  exact (((tensorRight (L (w))).map_isZero ((I (g)).map_isZero hi))).of_iso
    (ratioActualRelativeCompactIso U κ c α β f j sq Λ ψ B o G r i)

end DimensionGrowth
