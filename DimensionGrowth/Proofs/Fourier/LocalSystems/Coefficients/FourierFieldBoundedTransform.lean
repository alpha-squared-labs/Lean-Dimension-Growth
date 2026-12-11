/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldKernelConvolution
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierBoundedConstructible
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorAmplitude
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessTorsion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional

/-! Boundedness and constructibility of the coordinate Fourier transform on arbitrary geometric inputs with finite coefficients. -/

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
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
local notation "V" => Spec (.of (MvPolynomial (Fin m) Ω))
local notation "π" => fourierVectorBase Ω m
local notation "pair" => pullback (π) (π)
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "H" i => DerivedCategory.Plus.homologyFunctor (Sh) i
local notation "H₂" i => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (pair)) i
local notation "I" b => etaleModuleInverseImage.{0,0} Λ b
local notation "L" => fieldVectorPairingKernel k Ω m Λ ψ B o
local instance (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) :=
  hasSheafifyEtale X Λ


local notation "ex" => fieldVectorPairingKernel_exact k Ω m Λ ψ B o
local notation "integrand" X:arg => (etaleModuleDerivedTensorRight Λ (L) (ex)).obj
  ((etaleModuleDerivedInverseImagePlus.{0,0} Λ (p₁)).obj X)
local notation "F" => fieldCoordinateFourier k Ω m Λ ψ B o j
local notation "P₀" => vectorBoundedConstructible Ω m Λ

private def fieldShiftCohomology (X : DerivedCategory.Plus (Sh)) (i : ℤ) :
    (H i).obj ((F).obj X) ≅ (H ((m:ℤ)+i)).obj ((fieldCoordinateIntegral k Ω m Λ ψ B o j).obj X) :=
  ((DerivedCategory.Plus.homologyFunctor (Sh) 0).shiftIso (m:ℤ) i ((m:ℤ)+i) rfl).app _

/-- The ordinary cohomology of the integrand is inverse image followed by
tensor with the locally free pairing kernel, in the same degree. -/
private def fieldIntegrandHomology (X : DerivedCategory.Plus (Sh)) (q : ℤ) :
    (I (p₁)).obj ((H q).obj X) ⊗ (L) ≅
      (H₂ q).obj (integrand X) := by
  let T := tensorRight (L)
  let M := (etaleModuleDerivedInverseImagePlus.{0,0} Λ (p₁)).obj X
  have h := (ex)
  have := h.1
  have := h.2.1
  have := h.2.2
  exact T.mapIso (etaleModuleInverseImageHomologyIso Λ (p₁) X q) ≪≫
    ((Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso T q).app M).symm ≪≫
    (H₂ q).mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusIso T).app M).symm

/-- A bounded-below complex with constructible cohomology has constructible
cohomology after one normalized transform on affine m-space over Ω. -/
theorem fieldCoordinateFourier_constructible (X : DerivedCategory.Plus (Sh))
    (co : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj X)) (i : ℤ) :
    IsConstructibleEtaleModule Λ ((H i).obj ((F).obj X)) := by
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
  let K := integrand X
  have free := fieldVectorPairingKernel_locallyFree k Ω m Λ ψ B o
  have c (q : ℤ) : IsConstructibleEtaleModule Λ ((H₂ q).obj K) :=
    (IsConstructibleEtaleModule Λ).prop_of_iso (fieldIntegrandHomology k Ω m ψ B o X q)
      (isConstructibleEtaleModule_tensor_of_isLocallyFreeEtaleModule Λ
        (constructible_inverseImage (p₁) _ (co q)) free)
  have out := (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible site
      (X := site.obj _ hx) (Y := site.obj _ hy) (p₂) (j.baseChange sq) Λ).1 K
    (fun q ↦ ⟨(isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ site hx _).mp (c q),
      isTorsionEtaleModule_of_finite Λ _ _⟩) ((m:ℤ)+i)
  exact (IsConstructibleEtaleModule Λ).prop_of_iso (fieldShiftCohomology k Ω m ψ B o j X i).symm
    ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ site hy _).mpr out)

/-- For a finite coefficient ring, a single normalized transform sends an ordinary
cohomological interval [a,b] to [a−m,b+m]. The estimate is independent of the
compactification and applies to all sheaves of modules over the coefficient ring. -/
theorem fieldCoordinateFourier_amplitude (X : DerivedCategory.Plus (Sh)) (a b : ℤ)
    (lo : X.IsGE a) (hi : X.IsLE b) :
    ((F).obj X).IsGE (a-m) ∧
      ((F).obj X).IsLE (b+m) := by
  let K := integrand X
  have h := (ex)
  have := h.1
  have z (q : ℤ) (hz : IsZero ((H q).obj X)) : IsZero ((H₂ q).obj K) :=
    ((tensorRight (L)).map_isZero ((I (p₁)).map_isZero hz)).of_iso
      (fieldIntegrandHomology k Ω m ψ B o X q).symm
  have low : K.IsGE a := (DerivedCategory.Plus.isGE_iff ..).mpr fun q hq ↦
    z q ((DerivedCategory.Plus.isGE_iff ..).mp lo q hq)
  have high : K.IsLE b := (DerivedCategory.Plus.isLE_iff ..).mpr fun q hq ↦
    z q ((DerivedCategory.Plus.isLE_iff ..).mp hi q hq)
  let sq := IsPullback.of_hasPullback (π) (π)
  let out := derivedLowerShriek.{0,0} (p₂) (j.baseChange sq) Λ
  obtain ⟨c,fib⟩ := exists_fibre_bound Ω m j
  let G := derivedLowerShriek.{0,0} (p₂) (c.baseChange sq) Λ
  let e := (isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (p₂)
    (j.baseChange sq) (c.baseChange sq) Λ)).app K
  have low' : (out.obj K).IsGE a := isGE_derivedLowerShriek_obj Λ (p₂) (j.baseChange sq) K a
  have high' : (G.obj K).IsLE (b + (2*m : ℕ)) := (DerivedCategory.Plus.isLE_ι_obj_iff ..).mp
    (isLE_derivedLowerShriek_of_isTorsionPlus Λ (p₂) (c.baseChange sq) m fib K
      (isTorsionPlus_of_finite Λ _ K) b high)
  constructor
  · apply (DerivedCategory.Plus.isGE_iff ..).mpr
    intro i lt
    exact (DerivedCategory.Plus.isZero_homology_of_isGE (out.obj K) a ((m:ℤ)+i) (by omega)).of_iso
      (fieldShiftCohomology k Ω m ψ B o j X i)
  · apply (DerivedCategory.Plus.isLE_iff ..).mpr
    intro i gt
    exact (DerivedCategory.Plus.isZero_homology_of_isLE (G.obj K) (b+(2*m:ℕ)) ((m:ℤ)+i)
      (by push_cast; omega)).of_iso (fieldShiftCohomology k Ω m ψ B o j X i ≪≫
        (H ((m:ℤ)+i)).mapIso e)

/-- Restriction of the normalized Fourier integral to the full subcategory
of bounded complexes with constructible cohomology sheaves. -/
@[expose] def fieldBoundedCoordinateFourier : (P₀).FullSubcategory ⥤ (P₀).FullSubcategory :=
  (P₀).lift ((P₀).ι ⋙ (F)) fun X ↦ by
    obtain ⟨⟨⟨a,lo⟩,⟨b,hi⟩⟩,co⟩ := X.property
    obtain ⟨l,u⟩ := fieldCoordinateFourier_amplitude k Ω m ψ B o j X.obj a b
      ((DerivedCategory.Plus.isGE_iff ..).mpr lo) ((DerivedCategory.Plus.isLE_iff ..).mpr hi)
    exact ⟨⟨⟨a-m,(DerivedCategory.Plus.isGE_iff ..).mp l⟩,⟨b+m,(DerivedCategory.Plus.isLE_iff ..).mp u⟩⟩,
      fieldCoordinateFourier_constructible k Ω m ψ B o j X.obj co⟩

end DimensionGrowth.Fourier
