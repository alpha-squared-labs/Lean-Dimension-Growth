/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorConservative
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional

/-! Constructibility of every ordinary cohomology sheaf of a vector Fourier
transform with finite coefficients. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (k : Type) [Field k] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "π" => fourierVectorBase k m
local notation "pair" => pullback (π) (π)
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "H" i => DerivedCategory.Plus.homologyFunctor (Sh) i
local notation "H₂" i => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (pair)) i
local notation "I" b => etaleModuleInverseImage.{0,0} Λ b
local notation "L" => fourierVectorKernel k m Λ ψ B o
local instance (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) :=
  hasSheafifyEtale X Λ

/-- The ordinary cohomology of the integrand is inverse image followed by
tensor with the locally free pairing kernel, in the same degree. -/
def vectorIntegrandHomology (X : DerivedCategory.Plus (Sh)) (q : ℤ) :
    (I (p₁)).obj ((H q).obj X) ⊗ (L) ≅
      (H₂ q).obj (fourierVectorIntegrand k m Λ ψ B o X) := by
  let T := tensorRight (L)
  let M := (etaleModuleDerivedInverseImagePlus.{0,0} Λ (p₁)).obj X
  have h := fourierVectorKernel_exact k m Λ ψ B o
  have := h.1
  have := h.2.1
  have := h.2.2
  exact T.mapIso (etaleModuleInverseImageHomologyIso Λ (p₁) X q) ≪≫
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso T q).app M).symm ≪≫
    (H₂ q).mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso T).app M).symm

/-- A bounded-below complex with constructible cohomology has constructible
cohomology after one normalized transform on affine m-space over k. -/
theorem normalizedVector_constructible (X : DerivedCategory.Plus (Sh))
    (co : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj X)) (i : ℤ) :
    IsConstructibleEtaleModule Λ ((H i).obj ((normalizedVectorTransform k m Λ ψ B o j).obj X)) := by
  let sq := IsPullback.of_hasPullback (π) (π)
  have : LocallyOfFiniteType (p₂) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have : IsLocallyNoetherian (pair) := LocallyOfFiniteType.isLocallyNoetherian (p₂)
  have : CompactSpace ↥(pair) := QuasiCompact.compactSpace_of_compactSpace (p₂)
  have : IsNoetherian (pair) := ⟨⟩
  have : IsSeparated (p₂) := MorphismProperty.of_isPullback (P := @IsSeparated) sq inferInstance
  have : LocallyOfFinitePresentation (p₂) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 ‹_›
  let site := BigEtaleSite.ofSet ({(pair), (V)} : Set Scheme.{0})
  have hx : site.Contains (pair) := BigEtaleSite.contains_ofSet _ (by simp)
  have hy : site.Contains (V) := BigEtaleSite.contains_ofSet _ (by simp)
  have : CompactSpace (site.obj _ hy).obj := inferInstanceAs (CompactSpace (V))
  have : QuasiSeparatedSpace (site.obj _ hy).obj := inferInstanceAs (QuasiSeparatedSpace (V))
  let K := fourierVectorIntegrand k m Λ ψ B o X
  have free := isLocallyFreeEtaleModule_inverseImage Λ (fourierVectorPairing k m)
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)
  have c (q : ℤ) : IsConstructibleEtaleModule Λ ((H₂ q).obj K) :=
    (IsConstructibleEtaleModule Λ).prop_of_iso (vectorIntegrandHomology k m ψ B o X q)
      (isConstructibleEtaleModule_tensor_of_isLocallyFreeEtaleModule Λ
        (constructible_inverseImage (p₁) _ (co q)) free)
  have out := (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible site
      (X := site.obj _ hx) (Y := site.obj _ hy) (p₂) (j.baseChange sq) Λ).1 K
    (fun q ↦ ⟨(isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ site hx _).mp (c q),
      isTorsionEtaleModule_of_finite Λ _ _⟩) ((m:ℤ)+i)
  exact (IsConstructibleEtaleModule Λ).prop_of_iso (normalizedVectorCohomologyIso k m Λ ψ B o j X i).symm
    ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ site hy _).mpr out)

end DimensionGrowth.Fourier
