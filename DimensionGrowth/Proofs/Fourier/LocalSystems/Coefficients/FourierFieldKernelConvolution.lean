/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierSquareConvolution
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionKernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierKernelProduct

/-! Multiplication of the two original arithmetic pairing kernels over the
coordinate space of an arbitrary extension field. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option Elab.async false
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ

variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (m : ℕ)
local notation "line" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k Ω)))
local notation "plane" => Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 2) (algebraMap k Ω)))
local notation "P" K:arg => MvPolynomial (Fin 2) K
local notation "π" => fourierVectorBase Ω m
local notation "μ" => fourierVectorPairing Ω m ≫ (line)
local notation "q₁" => tripleProduct₁₂ (π) (π) (π)
local notation "q₂" => tripleProduct₂₃ (π) (π) (π)
local notation "x₀" K:arg => (MvPolynomial.X (0 : Fin 2) : P K)
local notation "x₁" K:arg => (MvPolynomial.X (1 : Fin 2) : P K)
local notation "ev" K:arg z:arg => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := K) z).toRingHom)

private theorem planeField_eval (p : P k) :
    (ev Ω (MvPolynomial.map (algebraMap k Ω) p)) ≫ (line) = (plane) ≫ (ev k p) := by
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change Polynomial.aeval _ (Polynomial.map (algebraMap k Ω) (Polynomial.C a)) =
      MvPolynomial.map (algebraMap k Ω) (Polynomial.aeval p (Polynomial.C a))
    simp [MvPolynomial.algebraMap_eq]
  · change Polynomial.aeval _ (Polynomial.map (algebraMap k Ω) Polynomial.X) =
      MvPolynomial.map (algebraMap k Ω) (Polynomial.aeval p Polynomial.X)
    simp

variable (Λ : Type) [CommRing Λ] [Finite Λ] [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local notation "I" t:arg => etaleModuleInverseImage.{0,0} Λ t
local notation "phase" => vectorConvolutionPhase Ω m ≫ (line)

/-- The original k-character evaluated on the Ω-coordinate pairing. -/
@[expose] def fieldVectorPairingKernel : EtaleModules.{0,0} Λ (pullback (π) (π)) := (I (μ)).obj (L)
local notation "K" => fieldVectorPairingKernel k Ω m Λ ψ B o

theorem fieldVectorPairingKernel_locallyFree : IsLocallyFreeEtaleModule Λ (K) :=
  isLocallyFreeEtaleModule_inverseImage Λ (μ) (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)

theorem fieldVectorPairingKernel_exact : IsExactTensorRight Λ (K) :=
  isExactTensorRight_of_isLocallyFreeEtaleModule (fieldVectorPairingKernel_locallyFree k Ω m Λ ψ B o)

/-- The product of the two Ω-kernels is the arithmetic character sheaf of
the sum of the two pairings, with the original k-character and base point. -/
theorem fieldVectorConvolutionKernel :
    Nonempty ((I (q₁)).obj (K) ⊗ (I (q₂)).obj (K) ≅ (I (phase)).obj (L)) := by
  let e := vectorPairingPlane Ω m ≫ (plane)
  have ha := projectPairing Ω m (q₁) 0 rfl (by rw [plane_spec,MvPolynomial.eval₂Hom_X']; rfl)
  have hb := projectPairing Ω m (q₂) 1
    (by rw [← pullback.condition,Category.assoc,Category.assoc,pullback.condition])
    (by rw [plane_spec,MvPolynomial.eval₂Hom_X']; rfl)
  have f₁ : (q₁) ≫ (μ) = e ≫ (ev k (x₀ k)) := by
    rw [← Category.assoc,ha,Category.assoc]
    exact congrArg (vectorPairingPlane Ω m ≫ ·) (by simpa only [MvPolynomial.map_X] using planeField_eval k Ω (x₀ k))
  have f₂ : (q₂) ≫ (μ) = e ≫ (ev k (x₁ k)) := by
    rw [← Category.assoc,hb,Category.assoc]
    exact congrArg (vectorPairingPlane Ω m ≫ ·) (by simpa only [MvPolynomial.map_X] using planeField_eval k Ω (x₁ k))
  have f₃ : (phase) = e ≫ (ev k ((x₀ k)+(x₁ k))) := by
    rw [vectorConvolutionPhase, Category.assoc]
    exact congrArg (vectorPairingPlane Ω m ≫ ·) (by simpa only [RingHom.map_add,MvPolynomial.map_X] using planeField_eval k Ω ((x₀ k)+(x₁ k)))
  obtain ⟨t⟩ := nonempty_tensor_etaleModuleInverseImage_artinSchreierLevelSheaf_iso (k := k) (g := Polynomial.X)
    (Λ := Λ) (ψ := ψ) (B := B) (hX := schemeSizeBelow_spec_polynomial k B)
    (hX' := schemeSizeBelow_spec_mvPolynomial k B (Fin 2)) (e := e)
    (φ₁ := Polynomial.aeval (x₀ k)) (φ₂ := Polynomial.aeval (x₁ k)) (φ₃ := Polynomial.aeval ((x₀ k)+(x₁ k)))
    (hφ := by simp) (hh₁ := f₁) (hh₂ := f₂) (hh₃ := f₃)
    (p₀ := o) (y := affineSpaceOrigin k (Fin 2))
    (hy₁ := affineSpaceOrigin_map k _ (by simp)) (hy₂ := affineSpaceOrigin_map k _ (by simp))
    (hy₃ := affineSpaceOrigin_map k _ (by
      rw [Polynomial.aeval_X,RingHom.map_add]
      simp only [MvPolynomial.constantCoeff_X,add_zero]))
  exact ⟨(((etaleModuleInverseImageCompIso Λ (q₁) (μ)).app _).symm ⊗ᵢ
    ((etaleModuleInverseImageCompIso Λ (q₂) (μ)).app _).symm) ≪≫ t⟩

/-- The unshifted integral with the Ω-coordinate kernel. -/
@[expose] def fieldCoordinateIntegral (j : CompactificationOf (Over.mk (π))) :=
  integralTransform Λ (π) (π) j (K) (fieldVectorPairingKernel_exact k Ω m Λ ψ B o)

/-- The normalized integral with the Ω-coordinate kernel. -/
@[expose] def fieldCoordinateFourier (j : CompactificationOf (Over.mk (π))) :=
  fieldCoordinateIntegral k Ω m Λ ψ B o j ⋙ shiftFunctor _ (m : ℤ)

end DimensionGrowth.Fourier
