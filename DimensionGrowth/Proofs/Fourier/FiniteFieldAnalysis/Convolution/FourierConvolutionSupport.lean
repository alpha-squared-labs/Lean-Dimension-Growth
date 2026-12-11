/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionFibre
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible

/-! Restriction of the compact convolution kernel to affine pairs of outer
vectors with an invertible component of their sum. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

section BaseChange
variable {Λ : Type} [CommRing Λ] [Finite Λ] {X Z X' Z' S : Scheme.{0}}
    {p : X ⟶ Z} {p' : X' ⟶ Z'} {a : X' ⟶ X} {b : Z' ⟶ Z} (sq : IsPullback a p' p b)
    (f : X ⟶ S) (s : X' ⟶ S) (phase : a ≫ f = s) (L : EtaleModules.{0,0} Λ S)
    (free : IsLocallyFreeEtaleModule Λ L) (j : CompactificationOf (Over.mk p))
local notation "I" t => etaleModuleDerivedInverseImagePlus.{0,0} Λ t
local notation "K" t => (etaleModuleInverseImage.{0,0} Λ t).obj L
local notation "ex" t => isExactTensorRight_of_isLocallyFreeEtaleModule
  (isLocallyFreeEtaleModule_inverseImage Λ t free)

/-- On the specified Cartesian square, restricting the relative kernel
integral is the integral over the new base with its actual restricted phase. -/
def relativeKernel_baseChange (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ Z)) :
    (I b).obj ((derivedLowerShriek.{0,0} p j Λ).obj
      ((etaleModuleDerivedTensorRight Λ (K f) (ex f)).obj ((I p).obj M))) ≅
    (derivedLowerShriek.{0,0} p' (j.baseChange sq) Λ).obj
      ((etaleModuleDerivedTensorRight Λ (K s) (ex s)).obj ((I p').obj ((I b).obj M))) := by
  let ha := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ a
    (isLocallyFreeEtaleModule_inverseImage Λ f free))
  let e : (etaleModuleInverseImage.{0,0} Λ a).obj (K f) ≅ (K s) := ((etaleModuleInverseImageCompIso Λ a f).app L).symm ≪≫ eqToIso (by rw [phase])
  let coeff := ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ a p).app M).symm ≪≫
    eqToIso (by rw [sq.w]) ≪≫ (etaleModuleDerivedInverseImagePlusCompIsoAny Λ p' b).app M
  let T := etaleModuleDerivedTensorRight Λ (K s) (ex s)
  let C := derivedLowerShriek.{0,0} p' (j.baseChange sq) Λ
  exact (isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ sq j)).app _ ≪≫ C.mapIso
    ((etaleModuleDerivedInverseImageTensorRightIso Λ a (K f) (ex f) ha).app _ ≪≫
      (etaleModuleDerivedTensorRightIsoOfIso Λ e ha (ex s)).app _ ≪≫ T.mapIso coeff)
end BaseChange

/-- Exact inverse image preserves both ordinary bounds and finite geometric
stalks of cohomology along every scheme morphism. -/
theorem inverseImage_boundedFinite {Λ : Type} [CommRing Λ] [Finite Λ] {X Y : Scheme.{0}} (b : X ⟶ Y)
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ Y)) (lo : ℤ) (n : ℕ)
    (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ
      ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ Y) d).obj M)) :
    let N := (etaleModuleDerivedInverseImagePlus.{0,0} Λ b).obj M
    N.IsGE lo ∧ N.IsLE (lo+n) ∧ ∀ d, lo ≤ d → d ≤ lo+n →
      ∀ (K : Type) [Field K] [IsAlgClosed K] (v : Spec (.of K) ⟶ X),
        Finite ((etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))).obj
          ((etaleModuleInverseImage.{0,0} Λ v).obj ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ X) d).obj N))) := by
  let e := etaleModuleInverseImageHomologyIso Λ b M
  let I := etaleModuleInverseImage.{0,0} Λ b
  refine ⟨(DerivedCategory.Plus.isGE_iff ..).mpr (fun d h ↦
    (I.map_isZero ((DerivedCategory.Plus.isGE_iff ..).mp lower d h)).of_iso (e d).symm),
    (DerivedCategory.Plus.isLE_iff ..).mpr (fun d h ↦
    (I.map_isZero ((DerivedCategory.Plus.isLE_iff ..).mp upper d h)).of_iso (e d).symm),?_⟩
  intro d l h K _ _ v
  have := finite_globalSections_inverseImage_of_isConstructible Λ (co d l h) K (v ≫ b)
  let t := (etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))).mapIso
    ((etaleModuleInverseImageCompIso Λ v b).app _ ≪≫ (etaleModuleInverseImage.{0,0} Λ v).mapIso (e d))
  exact Finite.of_equiv _ t.toLinearEquiv.toEquiv

variable (k : Type) [Field k] [Fintype k] (m : ℕ) {A : Type} [CommRing A] [Algebra k A]
    {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "out" => vectorOuterProjection k m
local notation "pair" => pullback (π) (π)
local notation "f" => vectorConvolutionPhase k m
local notation "L₀" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "catA" => EtaleModules.{0,0} Λ (Spec (.of A))
local notation "I" t => etaleModuleDerivedInverseImagePlus.{0,0} Λ t

/-- After integration over the middle vector, the actual convolution
kernel with arbitrary parameter coefficients restricts to zero on each
affine chart on which one coordinate of x+z is invertible. -/
theorem vectorConvolution_chartZero (x z : Fin m → A) (i : Fin m) (unitSlope : IsUnit (x i + z i))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (j : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (pair))) (lo : ℤ) (n : ℕ)
    (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ
      ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (pair)) d).obj M)) :
    IsZero ((I (vectorOuterPair k m x z)).obj ((derivedLowerShriek.{0,0} (out) j Λ).obj
      ((etaleModuleDerivedTensorRight Λ ((etaleModuleInverseImage.{0,0} Λ (f)).obj (L₀))
        (vectorConvolutionKernel_exact k m Λ ψ B o)).obj ((I (out)).obj M)))) := by
  let v := fun i ↦ x i + z i
  let s := Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k)
    ((∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (v i)) + MvPolynomial.C 0 : Poly A m)).toRingHom)
  obtain ⟨a,sq,phase⟩ := vectorConvolution_affinePhase k m x z
  have h : a ≫ (f) = s := by simpa only [s,v,map_zero,add_zero] using phase
  let e := relativeKernel_baseChange sq (f) s h (L₀) (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o) j M
  obtain ⟨l,hb,fib⟩ := inverseImage_boundedFinite (vectorOuterPair k m x z) M lo n lower upper co
  exact (vectorPhase_relativeZeroOfFiniteStalks ψ B o v 0 i unitSlope sum unit (j.baseChange sq) _ lo n l hb fib).of_iso e

end DimensionGrowth.Fourier
