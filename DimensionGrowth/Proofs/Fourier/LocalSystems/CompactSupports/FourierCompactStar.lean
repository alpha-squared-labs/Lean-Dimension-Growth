/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierKernelUpperSupport
import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorInversion
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportFunctoriality.BoundedBelowToDirectImage

/-! The compact-to-ordinary comparison on the normalized pairing integral
and the upper support estimate for kernels with proper support over frequency. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
variable (k : Type) [Field k] [Fintype k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "π" => fourierVectorBase k m
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "L" => fourierVectorKernel k m Λ ψ B o
local notation "F" => normalizedVectorTransform k m Λ ψ B o j
local notation "Fstar" => normalizedVectorStar Λ k m ψ B o
local notation "H" i => DerivedCategory.Plus.homologyFunctor _ i
local notation "st" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (s).hom

/-- The canonical morphism of normalized Fourier integrals on D⁺. -/
@[expose] def normalizedVectorCompactToStar : (F) ⟶ (Fstar) :=
  let K := etaleModuleDerivedInverseImagePlus.{0,0} Λ (p₁) ⋙ etaleModuleDerivedTensorRight Λ (L)
    (fourierVectorKernel_exact k m Λ ψ B o)
  let jc := j.baseChange (IsPullback.of_hasPullback (π) (π))
  Functor.whiskerRight (Functor.whiskerLeft K (derivedLowerShriekToDirectImage.{0,0} Λ (p₂) jc))
    (shiftFunctor _ (m:ℤ))

/-- In the range excluded by the signed support bound, the ordinary integral
has zero stalk. Thus the upper support condition for the compact integral is
equivalent to injectivity there of its canonical map to the ordinary integral. -/
theorem normalizedVector_upperSupport_iff_mono (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)))
    (l b : ℤ) (h : ℕ) (lo : M.IsGE l) (hi : M.IsLE (l+h)) (upper : etaleUpperSupport k Λ (π) M b) :
    etaleUpperSupport k Λ (π) ((F).obj M) b ↔ ∀ (i : ℤ) (s : GeometricPoint (V)) (n : ℕ),
      n ≤ residueTrdeg k (π) (s.hom default) → b < i+n →
      Mono ((st s).map ((H i).map ((normalizedVectorCompactToStar k m Λ ψ B o j).app M))) := by
  have star := normalizedVectorStar_upperSupport Λ k m ψ B o M l b h lo hi upper
  constructor
  · intro compact i s n hn high
    exact (compact i s n hn high).mono _
  · intro mono i s n hn high
    let u := (st s).map ((H i).map ((normalizedVectorCompactToStar k m Λ ψ B o j).app M))
    have : Mono u := mono i s n hn high
    exact IsZero.of_mono u (star i s n hn high)

/-- If the integrand comes from a proper subscheme over the frequency space,
its two normalized integrals are isomorphic at that input. -/
def normalizedVectorStarOfProperSupport (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)))
    {Z : Scheme.{0}} [CompactSpace Z] [QuasiSeparatedSpace Z]
    (i : Z ⟶ pullback (π) (π)) [IsProper i] [IsProper (i ≫ (p₂))]
    (N : DerivedCategory.Plus (EtaleModules.{0,0} Λ Z))
    (e : fourierVectorIntegrand k m Λ ψ B o M ≅ (etaleModuleDerivedDirectImage.{0,0} Λ i).obj N) :
    (F).obj M ≅ (Fstar).obj M := by
  let jc := j.baseChange (IsPullback.of_hasPullback (π) (π))
  let ji := CompactificationOf.ofProper i
  let jcomp := CompactificationOf.ofProper (i ≫ (p₂))
  let G := derivedLowerShriek.{0,0} (p₂) jc Λ
  let D := etaleModuleDerivedDirectImage.{0,0} Λ (p₂)
  let comp := (isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ i (p₂) ji jc jcomp)).app N
  exact (shiftFunctor _ (m:ℤ)).mapIso (G.mapIso (e ≪≫ ((derivedLowerShriekOfProperIso Λ i).app N).symm) ≪≫
    comp.symm ≪≫ (derivedLowerShriekOfProperIso Λ (i ≫ (p₂))).app N ≪≫
    (etaleModuleDerivedDirectImageComp.{0,0} Λ i (p₂) _ rfl).app N ≪≫ D.mapIso e.symm)

/-- The normalized compact transform preserves the upper support bound
when the paired input has proper support over the frequency space. -/
theorem normalizedVector_upperSupport_of_properSupport (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)))
    (l b : ℤ) (h : ℕ) (lo : M.IsGE l) (hi : M.IsLE (l+h)) (upper : etaleUpperSupport k Λ (π) M b)
    {Z : Scheme.{0}} [CompactSpace Z] [QuasiSeparatedSpace Z]
    (i : Z ⟶ pullback (π) (π)) [IsProper i] [IsProper (i ≫ (p₂))]
    (N : DerivedCategory.Plus (EtaleModules.{0,0} Λ Z))
    (e : fourierVectorIntegrand k m Λ ψ B o M ≅ (etaleModuleDerivedDirectImage.{0,0} Λ i).obj N) :
    etaleUpperSupport k Λ (π) ((F).obj M) b := by
  intro q s n hn high
  let cmp := normalizedVectorStarOfProperSupport k m Λ ψ B o j M i N e
  exact (normalizedVectorStar_upperSupport Λ k m ψ B o M l b h lo hi upper q s n hn high).of_iso
    ((st s).mapIso ((H q).mapIso cmp))

end DimensionGrowth.Fourier
