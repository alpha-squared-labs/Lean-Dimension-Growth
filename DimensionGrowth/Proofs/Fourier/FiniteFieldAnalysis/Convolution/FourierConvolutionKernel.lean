/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorFrequency
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel

/-! The actual square of the vector Fourier integral on the triple product
has the single phase ⟨t,x+z⟩. -/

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
set_option maxHeartbeats 800000
variable (k : Type) [Field k] (m : ℕ)
local notation "π" => fourierVectorBase k m
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "q₁" => tripleProduct₁₂ (π) (π) (π)
local notation "q₂" => tripleProduct₂₃ (π) (π) (π)
local notation "Y" => tripleProduct (π) (π) (π)
local notation "μ" => fourierVectorPairing k m
local notation "P" => MvPolynomial (Fin 2) k
local notation "e₀" => (Polynomial.aeval (MvPolynomial.X (0 : Fin 2) : P))
local notation "e₁" => (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : P))
local notation "e₂" => (Polynomial.aeval ((MvPolynomial.X (0 : Fin 2) : P) + MvPolynomial.X 1))

/-- The two successive pairings define a morphism to the plane of phase values. -/
def vectorPairingPlane : (Y) ⟶ Spec (.of (P)) :=
  Scheme.toSpecΓ _ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom
    (structureRingHom k (((q₁) ≫ (p₁)) ≫ (π)))
    ![affineLineCoordinate k ((q₁) ≫ (μ)),affineLineCoordinate k ((q₂) ≫ (μ))]))

/-- The sum of the two kernel phases, as a morphism to the affine line. -/
def vectorConvolutionPhase : (Y) ⟶ Spec (.of (Polynomial k)) :=
  vectorPairingPlane k m ≫ Spec.map (CommRingCat.ofHom (e₂).toRingHom)

private theorem plane_spec : specHomRingHom (vectorPairingPlane k m) = MvPolynomial.eval₂Hom
    (structureRingHom k (((q₁) ≫ (p₁)) ≫ (π)))
    ![affineLineCoordinate k ((q₁) ≫ (μ)),affineLineCoordinate k ((q₂) ≫ (μ))] :=
  specHomRingHom_toSpecΓ_comp_specMap _

/-- The sum of both Fourier pairings is a morphism over the original field. -/
theorem vectorConvolutionPhase_over :
    vectorConvolutionPhase k m ≫ affineLineStructureMap k = ((q₁) ≫ (p₁)) ≫ (π) := by
  apply hom_ext_of_specHomRingHom
  apply RingHom.ext
  intro c
  rw [specHomRingHom_comp_specMap, RingHom.comp_apply]
  change specHomRingHom (vectorConvolutionPhase k m) (Polynomial.C c) = _
  simp only [vectorConvolutionPhase,specHomRingHom_comp_specMap,RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_C,plane_spec,
    MvPolynomial.algebraMap_eq,MvPolynomial.eval₂Hom_C,structureRingHom]

private theorem projectPairing (q : (Y) ⟶ pullback (π) (π)) (i : Fin 2)
    (base : (q ≫ (p₁)) ≫ (π) = ((q₁) ≫ (p₁)) ≫ (π))
    (eq : specHomRingHom (vectorPairingPlane k m) (MvPolynomial.X i) = affineLineCoordinate k (q ≫ (μ))) :
    q ≫ (μ) = vectorPairingPlane k m ≫ Spec.map (CommRingCat.ofHom
      (Polynomial.aeval (MvPolynomial.X i : P)).toRingHom) := by
  apply hom_ext_of_specHomRingHom
  rw [specHomRingHom_comp,specHomRingHom_comp_specMap]
  refine Polynomial.ringHom_ext (fun x ↦ ?_) ?_
  · have hs : specHomRingHom (μ) = _ := specHomRingHom_toSpecΓ_comp_specMap _
    simp only [hs,RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_C,plane_spec,
      MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C,← base,Category.assoc,specHomRingHom_comp_apply,structureRingHom]
  · simpa only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_X,
      affineLineCoordinate,specHomRingHom_comp_apply] using eq.symm

/-- On every test scheme this morphism is the dot product of the middle vector
and the sum of the outer vectors. -/
theorem vectorConvolutionPhase_coordinate {Z : Scheme.{0}} (u : Z ⟶ (Y)) :
    affineLineCoordinate k (u ≫ vectorConvolutionPhase k m) = ∑ i : Fin m,
      specHomRingHom (u ≫ (q₁) ≫ (p₂)) (MvPolynomial.X i) *
      (specHomRingHom (u ≫ (q₁) ≫ (p₁)) (MvPolynomial.X i) +
       specHomRingHom (u ≫ (q₂) ≫ (p₂)) (MvPolynomial.X i)) := by
  have phase : affineLineCoordinate k (u ≫ vectorConvolutionPhase k m) =
      affineLineCoordinate k ((u ≫ (q₁)) ≫ (μ)) + affineLineCoordinate k ((u ≫ (q₂)) ≫ (μ)) := by
    have sum : affineLineCoordinate k (vectorConvolutionPhase k m) =
        affineLineCoordinate k ((q₁) ≫ (μ)) + affineLineCoordinate k ((q₂) ≫ (μ)) := by
      simp only [affineLineCoordinate,vectorConvolutionPhase,specHomRingHom_comp_specMap,RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.aeval_X,RingHom.map_add,plane_spec,
        MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [Category.assoc,Category.assoc]
    exact (congrArg u.appTop.hom sum).trans (map_add _ _ _)
  rw [phase,fourierVectorPairing_coordinate,fourierVectorPairing_coordinate,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc,Category.assoc,Category.assoc,Category.assoc,
    ← show (q₁) ≫ (p₂) = (q₂) ≫ (p₁) from pullback.condition]
  ring

variable (Λ : Type) [CommRing Λ] [Finite Λ] [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
  (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "K" => fourierVectorKernel k m Λ ψ B o

local instance (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) :=
  hasSheafifyEtale X Λ

/-- The tensor of the two actual Fourier sheaves on the triple product is
the Artin–Schreier sheaf of their sum. -/
theorem vectorConvolutionKernel :
    Nonempty ((etaleModuleInverseImage.{0,0} Λ (q₁)).obj (K) ⊗
      (etaleModuleInverseImage.{0,0} Λ (q₂)).obj (K) ≅
      (etaleModuleInverseImage.{0,0} Λ (vectorConvolutionPhase k m)).obj (L)) := by
  have h₁ := projectPairing k m (q₁) 0 rfl (by rw [plane_spec,MvPolynomial.eval₂Hom_X']; rfl)
  have h₂ := projectPairing k m (q₂) 1
    (by rw [← pullback.condition,Category.assoc,Category.assoc,pullback.condition]) (by rw [plane_spec,MvPolynomial.eval₂Hom_X']; rfl)
  obtain ⟨e⟩ := nonempty_tensor_etaleModuleInverseImage_artinSchreierLevelSheaf_iso (k := k) (g := Polynomial.X)
    (Λ := Λ) (ψ := ψ) (B := B) (hX := schemeSizeBelow_spec_polynomial k B)
    (hX' := schemeSizeBelow_spec_mvPolynomial k B (Fin 2)) (e := vectorPairingPlane k m)
    (φ₁ := e₀) (φ₂ := e₁) (φ₃ := e₂) (hφ := by simp) (hh₁ := h₁) (hh₂ := h₂) (hh₃ := rfl)
    (p₀ := o) (y := affineSpaceOrigin k (Fin 2))
    (hy₁ := affineSpaceOrigin_map k _ (by simp)) (hy₂ := affineSpaceOrigin_map k _ (by simp))
    (hy₃ := affineSpaceOrigin_map k _ (by
      rw [Polynomial.aeval_X, RingHom.map_add]
      simp only [MvPolynomial.constantCoeff_X,add_zero]))
  exact ⟨(((etaleModuleInverseImageCompIso Λ (q₁) (μ)).app _).symm ⊗ᵢ
    ((etaleModuleInverseImageCompIso Λ (q₂) (μ)).app _).symm) ≪≫ e⟩

@[expose] def vectorTripleProjection : (Y) ⟶ Spec (.of (MvPolynomial (Fin m) k)) := (q₂) ≫ (p₂)
local notation "K₃" => (etaleModuleInverseImage.{0,0} Λ (vectorConvolutionPhase k m)).obj (L)

theorem vectorConvolutionKernel_exact : IsExactTensorRight Λ (K₃) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o))

end DimensionGrowth.Fourier
