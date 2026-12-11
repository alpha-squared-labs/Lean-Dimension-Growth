/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricUpperSupport
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportCoordinates
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional

/-! The geometric finite transform sends bounded constructible inputs with
upper support t to stalk loci of affine dimension at most t-i in degree i. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (Ω : Type) [Field Ω] [Algebra k Ω] (m : ℕ)
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "V" => Spec (.of (MvPolynomial (Fin m) Ω))
local notation "W" => Spec (.of (MvPolynomial (Fin m) (MvPolynomial (Fin m) Ω)))
local notation "π" => fourierVectorBase Ω m
local notation "src" => Spec.map (CommRingCat.ofHom (blockInput k Ω m).toRingHom)
local notation "pr" => blockProjection Ω m
local notation "G" => blockIntegrand k Ω m Λ ψ B o
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (V)) i
local notation "HW" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (W)) i
local notation "D" => DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))
local notation "F" j:arg => relativeVectorTransform k Ω m Λ ψ B o j
local notation "freq" w:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := Ω) w).toRingHom)

/-- Every ordinary cohomology sheaf of the geometric relative Fourier
transform is constructible when the input has constructible cohomology. -/
theorem relativeVector_constructible (j : CompactificationOf (Over.mk (pr))) (M : D)
    (co : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj M)) (i : ℤ) :
    IsConstructibleEtaleModule Λ ((H i).obj ((F j).obj M)) := by
  let sq := blockVector_square Ω m
  have : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (pr) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have : LocallyOfFinitePresentation (pr) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 ‹_›
  let site := BigEtaleSite.ofSet ({(W),(V)} : Set Scheme.{0})
  have hx : site.Contains (W) := BigEtaleSite.contains_ofSet _ (by simp)
  have hy : site.Contains (V) := BigEtaleSite.contains_ofSet _ (by simp)
  have : CompactSpace (site.obj _ hy).obj := inferInstanceAs (CompactSpace (V))
  have : QuasiSeparatedSpace (site.obj _ hy).obj := inferInstanceAs (QuasiSeparatedSpace (V))
  let g := Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (blockPair Ω m)).toRingHom)
  have free := isLocallyFreeEtaleModule_inverseImage Λ g (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)
  let K := (G).obj M
  have c (q : ℤ) : IsConstructibleEtaleModule Λ ((HW q).obj K) :=
    (IsConstructibleEtaleModule Λ).prop_of_iso (blockIntegrand_homology k Ω m Λ ψ B o M q)
      (isConstructibleEtaleModule_tensor_of_isLocallyFreeEtaleModule Λ (constructible_inverseImage (src) _ (co q)) free)
  have out := (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible site
    (X := site.obj _ hx) (Y := site.obj _ hy) (pr) j Λ).1 K (fun q ↦
      ⟨(isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ site hx _).mp (c q),
        isTorsionEtaleModule_of_finite Λ _ _⟩) ((m:ℤ)+i)
  let e := ((H 0).shiftIso (m:ℤ) i ((m:ℤ)+i) rfl).app ((derivedLowerShriek.{0,0} (pr) j Λ).obj K)
  exact (IsConstructibleEtaleModule Λ).prop_of_iso e.symm
    ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ site hy _).mpr out)

/-- The affine dimension of any set of frequencies with nonzero degree-`i` stalk is at most `t-i`. -/
theorem relativeVector_frequencyDimension (j : CompactificationOf (Over.mk (pr))) (M : D) [Countable Ω] (unit : IsUnit (Fintype.card k : Λ))
    (sum : ∑ a : k, ψ a = 0) (l t : ℤ) (h : ℕ) (lo : M.IsGE l) (hi : M.IsLE (l+h))
    (upper : etaleUpperSupport Ω Λ (π) M t) (co : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj M))
    (i : ℤ) (S : Set (Vec Ω m))
    (live : ∀ w ∈ S, ¬ IsZero ((etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))).obj
      ((etaleModuleInverseImage.{0,0} Λ (freq w)).obj ((H i).obj ((F j).obj M))))) :
    dimAtMost S (t-i) :=
  etaleUpperSupport_affineDim Λ ((F j).obj M) t i
    (relativeVector_upperSupport k Ω m Λ ψ B o unit sum j M l t h lo hi upper)
    (relativeVector_constructible k Ω m Λ ψ B o j M co i) S
    (fun w hw ↦ frequencyPoint_mem_support Λ _ w (live w hw))

end DimensionGrowth.Fourier
