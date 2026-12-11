/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessTorsion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.EventualFibreDimension
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Ordinary cohomological amplitude of the normalized Fourier transform on affine space. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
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
local notation "H" q => DerivedCategory.Plus.homologyFunctor (Sh) q
local notation "I" f => etaleModuleInverseImage.{0,0} Λ f
local notation "L" => fourierVectorKernel k m Λ ψ B o
local instance (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) :=
  hasSheafifyEtale X Λ

omit [Fintype k] in
include j in
private theorem exists_fibre_bound :
    ∃ c : CompactificationOf (Over.mk (π)), ∀ y,
      topologicalKrullDim ((c.baseChange (IsPullback.of_hasPullback (π) (π))).toBase.fiber y) ≤ m := by
  let f : (V) ⟶ j.space := j.immersion
  have : IsOpenImmersion f := j.property.1
  have : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  let q := f.imageι ≫ j.toBase
  have proper : IsProper q := inferInstanceAs (IsProper (f.imageι ≫ j.toBase))
  have : LocallyOfFiniteType q := proper.toLocallyOfFiniteType
  have : QuasiCompact q := @AlgebraicGeometry.instQuasiCompactOfUniversallyClosed _ _ _ proper.toUniversallyClosed
  let g : Over.mk (π) ⟶ Over.mk q := Over.homMk f.toImage (by
    change f.toImage ≫ f.imageι ≫ j.toBase = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact j.obj.hom.w)
  let c : CompactificationOf (Over.mk (π)) :=
    ⟨StructuredArrow.mk g, inferInstanceAs (IsOpenImmersion f.toImage), inferInstanceAs (IsProper q)⟩
  have dim : topologicalKrullDim (V) ≤ m := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin m) k)) ≤ m
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  have small := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange k q f.toImage f.toImage.denseRange).trans dim
  refine ⟨c, EventualFibreDimension.fiber_dimension_le_of_isPullback _ _ q (π)
    (IsPullback.of_hasPullback q (π)) m ?_⟩
  exact fun y ↦ ((q.fiberι y).isEmbedding.isInducing.topologicalKrullDim_le).trans small

/-- For a finite coefficient ring, a single normalized transform sends an ordinary
cohomological interval [a,b] to [a−m,b+m]. The estimate is independent of the
compactification and applies to all sheaves of modules over the coefficient ring. -/
theorem normalizedVector_amplitude (X : DerivedCategory.Plus (Sh)) (a b : ℤ)
    (lo : X.IsGE a) (hi : X.IsLE b) :
    ((normalizedVectorTransform k m Λ ψ B o j).obj X).IsGE (a-m) ∧
      ((normalizedVectorTransform k m Λ ψ B o j).obj X).IsLE (b+m) := by
  let K := fourierVectorIntegrand k m Λ ψ B o X
  let H₂ := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (pair))
  have h := fourierVectorKernel_exact k m Λ ψ B o
  have := h.1
  have z (q : ℤ) (hz : IsZero ((H q).obj X)) : IsZero ((H₂ q).obj K) :=
    ((tensorRight (L)).map_isZero ((I (p₁)).map_isZero hz)).of_iso
      (vectorIntegrandHomology k m ψ B o X q).symm
  have low : K.IsGE a := (DerivedCategory.Plus.isGE_iff ..).mpr fun q hq ↦
    z q ((DerivedCategory.Plus.isGE_iff ..).mp lo q hq)
  have high : K.IsLE b := (DerivedCategory.Plus.isLE_iff ..).mpr fun q hq ↦
    z q ((DerivedCategory.Plus.isLE_iff ..).mp hi q hq)
  let sq := IsPullback.of_hasPullback (π) (π)
  let F := derivedLowerShriek.{0,0} (p₂) (j.baseChange sq) Λ
  obtain ⟨c,fib⟩ := exists_fibre_bound k m j
  let G := derivedLowerShriek.{0,0} (p₂) (c.baseChange sq) Λ
  let e := (isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (p₂)
    (j.baseChange sq) (c.baseChange sq) Λ)).app K
  have low' : (F.obj K).IsGE a := isGE_derivedLowerShriek_obj Λ (p₂) (j.baseChange sq) K a
  have high' : (G.obj K).IsLE (b + (2*m : ℕ)) := (DerivedCategory.Plus.isLE_ι_obj_iff ..).mp
    (isLE_derivedLowerShriek_of_isTorsionPlus Λ (p₂) (c.baseChange sq) m fib K
      (isTorsionPlus_of_finite Λ _ K) b high)
  constructor
  · apply (DerivedCategory.Plus.isGE_iff ..).mpr
    intro i lt
    exact (DerivedCategory.Plus.isZero_homology_of_isGE (F.obj K) a ((m:ℤ)+i) (by omega)).of_iso
      (normalizedVectorCohomologyIso k m Λ ψ B o j X i)
  · apply (DerivedCategory.Plus.isLE_iff ..).mpr
    intro i gt
    exact (DerivedCategory.Plus.isZero_homology_of_isLE (G.obj K) (b+(2*m:ℕ)) ((m:ℤ)+i)
      (by push_cast; omega)).of_iso (normalizedVectorCohomologyIso k m Λ ψ B o j X i ≪≫
        (H ((m:ℤ)+i)).mapIso e)

end DimensionGrowth.Fourier
