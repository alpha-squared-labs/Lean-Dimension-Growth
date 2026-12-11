/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorFrequency
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateBaseChange

/-! Pullback of the normalized arithmetic Fourier integral to another base,
including its algebraic closure. The character kernel is the pullback of
the original Artin–Schreier sheaf, with its original arithmetic character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

section Square
variable {X S Y : Scheme.{0}} (π : X ⟶ S) (g : Y ⟶ S)
local notation "v" => pullback.fst π g
local notation "r" => pullback.snd π g
local notation "p₁" => pullback.fst π π
local notation "p₂" => pullback.snd π π
local notation "s₁" => pullback.fst (r) (r)
local notation "s₂" => pullback.snd (r) (r)

/-- The map of the product of vector spaces after changing the base. -/
@[expose] def fourierProductBaseChangeMap : pullback (r) (r) ⟶ pullback π π :=
  pullback.lift (f := π) (g := π) ((s₁) ≫ (v)) ((s₂) ≫ (v)) (by
    rw [Category.assoc,Category.assoc,pullback.condition (f := π) (g := g),←Category.assoc,←Category.assoc,
      pullback.condition (f := r) (g := r)])

/-- The frequency projection in the base-changed product is the actual pullback of the original projection. -/
theorem fourierProductBaseChange_isPullback : IsPullback (fourierProductBaseChangeMap π g) (s₂) (p₂) (v) := by
  refine IsPullback.of_right (h₁₂ := p₁) (h₂₂ := π) (v₁₃ := π) ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback π π)
  rw [show fourierProductBaseChangeMap π g ≫ (p₁) = (s₁) ≫ (v) from pullback.lift_fst ..,pullback.condition (f := π) (g := g)]
  exact (IsPullback.of_hasPullback (r) (r)).paste_horiz (IsPullback.of_hasPullback π g)
end Square

variable (k : Type) [Field k] [Fintype k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m))) {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k))
local notation "π" => fourierVectorBase k m
local notation "v" => pullback.fst (π) g
local notation "r" => pullback.snd (π) g
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "s₁" => pullback.fst (r) (r)
local notation "s₂" => pullback.snd (r) (r)
local notation "t" => fourierProductBaseChangeMap (π) g
local notation "L" => fourierVectorKernel k m Λ ψ B o
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "C" S:arg => DerivedCategory.Plus (EtaleModules.{0,0} Λ S)
local notation "j₂" => j.baseChange (IsPullback.of_hasPullback (π) (π))
local notation "j'" => (j₂).baseChange (fourierProductBaseChange_isPullback (π) g)

/-- Exactness of the same character kernel after geometric base change. -/
theorem fourierGeometricKernel_exact : IsExactTensorRight Λ ((I (t)).obj (L)) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (t)
    (isLocallyFreeEtaleModule_inverseImage Λ (fourierVectorPairing k m) (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)))
local notation "tensor" => etaleModuleDerivedTensorRight Λ ((I (t)).obj (L)) (fourierGeometricKernel_exact k m Λ ψ B o g)

/-- Normalized Fourier over the new base with the pulled-back arithmetic kernel. -/
@[expose] def geometricVectorFourierTransform : (C (pullback (π) g)) ⥤ (C (pullback (π) g)) :=
  (D (s₁)) ⋙ tensor ⋙ derivedLowerShriek.{0,0} (s₂) (j') Λ ⋙ shiftFunctor _ (m : ℤ)

/-- At every finite coefficient precision, Fourier on a complex pulled to the
new base agrees with pullback of its arithmetic Fourier transform. -/
def normalizedVectorFourier_geometricBaseChange (K : C (V)) :
    (D (v)).obj ((normalizedVectorTransform k m Λ ψ B o j).obj K) ≅
      (geometricVectorFourierTransform k m Λ ψ B o j g).obj ((D (v)).obj K) := by
  let sq := fourierProductBaseChange_isPullback (π) g
  let J := (j₂).baseChange sq
  let ex := fourierGeometricKernel_exact k m Λ ψ B o g
  let twisted := fourierVectorIntegrand k m Λ ψ B o K
  let tensors := (etaleModuleDerivedInverseImageTensorRightIso Λ (t) (L) (fourierVectorKernel_exact k m Λ ψ B o) ex).app ((D (p₁)).obj K)
  let base : (D (t)).obj ((D (p₁)).obj K) ≅ (D (s₁)).obj ((D (v)).obj K) :=
    ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ (t) (p₁)).app K).symm ≪≫
      eqToIso (by rw [show (t) ≫ (p₁) = (s₁) ≫ (v) from pullback.lift_fst ..]) ≪≫
        (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (s₁) (v)).app K
  let bc := (isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ sq (j₂))).app twisted
  exact ((D (v)).commShiftIso (m : ℤ)).app _ ≪≫ (shiftFunctor _ (m:ℤ)).mapIso
    (bc ≪≫ (derivedLowerShriek.{0,0} (s₂) J Λ).mapIso (tensors ≪≫ (tensor).mapIso base))

end DimensionGrowth.Fourier
