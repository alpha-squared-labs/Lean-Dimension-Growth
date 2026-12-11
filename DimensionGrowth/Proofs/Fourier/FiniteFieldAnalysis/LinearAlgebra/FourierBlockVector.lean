/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockIntegral
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVecLineGeometry
public import StacksFrontier.AlgebraicGeometry.ProjBaseChange.Chart

/-! The double polynomial ring is the fibre product in the vector Fourier
transform, with the two projections and the actual sum pairing. -/
public noncomputable section
open AlgebraicGeometry Stacks.Blowup CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ)
local notation "V" => MvPolynomial (Fin m) k
local notation "W" => MvPolynomial (Fin m) (MvPolynomial (Fin m) k)
local notation "f" => fourierVectorBase k m
local notation "p₁" => pullback.fst (f) (f)
local notation "p₂" => pullback.snd (f) (f)
local notation "a" => Spec.map (CommRingCat.ofHom (blockInput k k m).toRingHom)
local notation "b" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : (V) →+* (W)))
local notation "μ" => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (blockPair k m)).toRingHom)
local notation "ι" => specHomRingHom (𝟙 (Spec (.of (W))))

/-- The two polynomial projections give the Cartesian square defining the vector product. -/
theorem blockVector_square : IsPullback (a) (b) (f) (f) := by
  have sq := Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map
    (MvPolynomial.C : k →+* (V)) (Fin m)
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ sq).flip

/-- Identification of the polynomial affine product with the vector fibre product. -/
@[expose] def blockVector_planeIso := (blockVector_square k m).isoPullback
local notation "z" => (blockVector_planeIso k m).hom

theorem blockVector_input : (z) ≫ (p₁) = (a) := IsPullback.isoPullback_hom_fst _
theorem blockVector_frequency : (z) ≫ (p₂) = (b) := IsPullback.isoPullback_hom_snd _

private theorem ringHom_dot {A S : Type} [CommRing A] [CommRing S] (n : ℕ)
    (h : A →+* S) (s t : Fin n → A) :
    h (∑ i, s i * t i) = ∑ i, h (s i) * h (t i) := by simp

/-- The geometric pairing has polynomial coordinate equal to the full dot product. -/
theorem blockVector_pairing : (z) ≫ fourierVectorPairing k m = (μ) := by
  apply hom_ext_of_specHomRingHom
  apply Polynomial.ringHom_ext
  · intro c
    have hs : specHomRingHom (fourierVectorPairing k m) = _ := specHomRingHom_toSpecΓ_comp_specMap _
    rw [specHomRingHom_comp_apply,hs]
    simp only [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,structureRingHom,
      ← specHomRingHom_comp_apply,blockVector_input,specHomRingHom_comp_specMap,specHomRingHom_specMap,
      RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_C]
    exact congrArg (ι) ((blockInput k k m).commutes c)
  · change affineLineCoordinate k ((z) ≫ fourierVectorPairing k m) = _
    rw [fourierVectorPairing_coordinate,blockVector_input,blockVector_frequency]
    change (∑ i : Fin m, specHomRingHom (a) (MvPolynomial.X i) * specHomRingHom (b) (MvPolynomial.X i)) = _
    change _ = specHomRingHom (μ) Polynomial.X
    conv_rhs => rw [specHomRingHom_specMap]
    change _ = (ι) ((Polynomial.aeval (R := k) (blockPair k m)) Polynomial.X)
    rw [Polynomial.aeval_X,show (ι) (blockPair k m) = _ from ringHom_dot m (ι)
      (fun i => (MvPolynomial.X i : W)) (fun i => MvPolynomial.C (MvPolynomial.X i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [specHomRingHom_specMap,specHomRingHom_specMap]
    change (ι) (MvPolynomial.map (MvPolynomial.C : k →+* (V)) (MvPolynomial.X i)) * _ = _
    rw [MvPolynomial.map_X]
    rfl

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "I" g:arg => etaleModuleInverseImage.{0,0} Λ g
local notation "P" g:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ g
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "T" => affineFourierTwist k Λ ψ B o (blockPair k m)

/-- On the vector fibre product the chosen Fourier integrand pulls back to
the polynomial dot-product twist of the original input. -/
def blockVector_integrandIso (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (V))))) :
    (P (z)).obj (fourierVectorIntegrand k m Λ ψ B o K) ≅ (blockIntegrand k k m Λ ψ B o).obj K := by
  let F := fourierVectorKernel k m Λ ψ B o
  have flat := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (z)
    (isLocallyFreeEtaleModule_inverseImage Λ (fourierVectorPairing k m)
      (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)))
  let phase : (I (z)).obj F ≅ (I (μ)).obj (L) :=
    ((etaleModuleInverseImageCompIso Λ (z) (fourierVectorPairing k m)).app (L)).symm ≪≫
      eqToIso (by rw [blockVector_pairing])
  let input : (P (z)).obj ((P (p₁)).obj K) ≅ (P (a)).obj K :=
    ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ (z) (p₁)).app K).symm ≪≫ eqToIso (by rw [blockVector_input])
  exact (etaleModuleDerivedInverseImageTensorRightIso Λ (z) F (fourierVectorKernel_exact k m Λ ψ B o) flat).app _ ≪≫
    (etaleModuleDerivedTensorRightIsoOfIso Λ phase flat (affineFourierPhase_exact k Λ ψ B o (blockPair k m))).app _ ≪≫
    (T).mapIso input

end DimensionGrowth.Fourier
