/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformSelectorTests
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralPatternParameters
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierJointEquationDegrees
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierJointEquationDegrees

/-! The relative affine coordinates in the polynomial tests of the
canonical selector and their specializations on the original joint graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def fibreAsJoint (R : Type) [CommRing R] (p n : ℕ) : Poly (Poly R p) n →+* Poly R (p+n) :=
  eval₂Hom (rename (Fin.castAdd n)).toRingHom (fun i ↦ X (Fin.natAdd p i))

theorem jointAsFibre_fibreAsJoint (R : Type) [CommRing R] (p n : ℕ) :
    (jointAsFibre R p n).comp (fibreAsJoint R p n) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro f
    change jointAsFibre R p n (eval₂ _ _ (C f)) = C f
    rw [eval₂_C]
    have id : (jointAsFibre R p n).comp (rename (R:=R) (Fin.castAdd n)).toRingHom = C := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [jointAsFibre]
      · intro i
        simp [jointAsFibre]
    exact DFunLike.congr_fun id f
  · intro i
    simp [fibreAsJoint,jointAsFibre,-Fin.natAdd_eq_addNat]

variable {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b)
local notation "B₀" => IntegralPatternRing (p+n) b s
local notation "R₀" => Poly (B₀) p
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) φ))

abbrev relativeIntegralPatternLocus : Set (Spec (.of (Poly (R₀) n))) :=
  (Spec.map (CommRingCat.ofHom (jointAsFibre (B₀) p n))) ⁻¹' integralPatternLocus s (p+n)

theorem relativeIntegralPatternLocus_constructible : IsConstructible (relativeIntegralPatternLocus p n s) :=
  (Spec.map (CommRingCat.ofHom (jointAsFibre (B₀) p n))).isConstructible_preimage (integralPatternLocus_constructible s (p+n))

/-- Evaluating the fibre at x after specializing the coefficients and the
original parameters z is membership of (z,x) in the original joint pattern. -/
theorem relativeIntegralPatternLocus_point {K : Type} [Field K] (θ : (B₀) →+* K)
    (z : Vec K p) (x : Vec K n) :
    (sp ((eval z).comp (MvPolynomial.map θ))) (CurveMarkedIdeal.parameterPoint (aeval x)) ∈ relativeIntegralPatternLocus p n s ↔
      Fin.append z x ∈ integralPatternFibre s θ := by
  let a := (eval z).comp (MvPolynomial.map (σ := Fin p) θ)
  have ev (f : Poly (B₀) (p+n)) : eval x (MvPolynomial.map a (jointAsFibre (B₀) p n f)) =
      eval (Fin.append z x) (MvPolynomial.map θ f) := by
    dsimp only [a]
    rw [← MvPolynomial.map_map,jointAsFibre_map,jointAsFibre_eval]
  change _ ∈ integralPatternLocus s (p+n) ↔ _ ∈ integralPatternLocus s (p+n)
  apply iff_of_eq
  congr 1
  apply PrimeSpectrum.ext
  ext f
  change aeval x (MvPolynomial.map a (jointAsFibre (B₀) p n f)) = 0 ↔
    eval (Fin.append z x) (MvPolynomial.map θ f) = 0
  change eval x (MvPolynomial.map a (jointAsFibre (B₀) p n f)) = 0 ↔ _
  rw [ev]

end DimensionGrowth.Fourier
