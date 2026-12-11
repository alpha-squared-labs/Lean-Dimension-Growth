/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryTorsorLayers

/-! Unweighted torsor cohomology suffices for the original signed cell after
recombining the punctured line with the finite étale roots. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 600000

section Cell
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (d : Poly K (p+1))
  (h : Poly K p) (live : h ∉ Q.asIdeal) (closed : integralCellClosedRootLisse p n s a θ Q d h)
local notation "quotRing" => Poly K p ⧸ Q.asIdeal
local notation "c₀" => Ideal.Quotient.mk Q.asIdeal h
local notation "baseRing" => Localization.Away (c₀)
local notation "lineX" => Spec (.of (Polynomial (baseRing)))
local notation "G" => (componentPhaseBoundaryPolynomial Q d).map (algebraMap (quotRing) (baseRing))
local notation "O" => (show (lineX).Opens from PrimeSpectrum.basicOpen (G))
local notation "baseProjection" => Spec.map (CommRingCat.ofHom (Polynomial.C : baseRing →+* Polynomial (baseRing)))
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (weight) (weight)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (weight)).1
local notation "I" Λ:arg k:arg => etaleModuleInverseImage.{0,0} Λ k
variable {W : Scheme.{0}}
  (t : W ⟶ Spec (.of (integralSignedCellRing s (p+n+2) a (integralSignedGraphWeightIndex p n))))
  (g : W ⟶ Spec (.of (Polynomial (Localization.Away (Ideal.Quotient.mk Q.asIdeal h)))))
  (square : IsPullback t g (integralSignedCellProjection s a (integralSignedGraphWeightIndex p n) (integralSignedGraphPhaseIndices p n))
    (Spec.map (CommRingCat.ofHom (phaseRootModelMap (MvPolynomial.map θ) Q
       (Polynomial.mapRingHom (algebraMap _ (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))))))))
  (j : CompactificationOf (Over.mk g)) (C : CompactificationOf (Over.mk
    (Spec.map (CommRingCat.ofHom (Polynomial.C : Localization.Away (Ideal.Quotient.mk Q.asIdeal h) →+* _)))))
  {Λ : Type} [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ] (ρ : ZMod 2 →+* Λ)

variable (k : Type) [Field k] [Fintype k] [Algebra k (Polynomial (Localization.Away (Ideal.Quotient.mk Q.asIdeal h)))] (χ : AddChar k Λ)
  (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
  (r : Polynomial (Localization.Away (Ideal.Quotient.mk Q.asIdeal h)))
local notation "L" => affineFourierPhase k Λ χ B o r
local notation "sign" => (I Λ t).obj (finiteKummerCoefficient (u) (et) Λ)
local notation "sing" => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ W) 0
local notation "push" => derivedLowerShriek.{0,0} g j Λ
local notation "H" T:arg i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ T) i
local notation "vOpen" => Scheme.Opens.ι (X := (lineX)) (O)
local notation "UO" => Scheme.Opens.toScheme (X := (lineX)) (O)
local notation "openMap" => (vOpen) ≫ baseProjection
local notation "jt" => (C.restrictOpen (vOpen))


include square live closed ρ in
/-- For every actual specialized signed cell and every additive-phase value on
its parameter line, all degrees of the original compact integral are lisse if
the untwisted ordinary layers on its additive torsor have lisse compact images. -/
theorem originalSignedCell_integral_of_untwistedTorsor
    (sameRoots : hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (c₀)) (odd : ringChar k ≠ 2)
    (on : @UntwistedOpenTorsorLayers k inferInstance Λ inferInstance (Polynomial (baseRing)) inferInstance r
      (UO) (Spec (.of (baseRing))) W (vOpen) g j (openMap) (sign)) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ (Spec (.of (baseRing))).smallEtaleTopology ((H (Spec (.of (baseRing))) i).obj
      ((derivedLowerShriek.{0,0} (baseProjection) C Λ).obj
        ((push).obj ((sing).obj ((sign) ⊗ (I Λ g).obj (L)))))) := by
  have : IsDomain (baseRing) := Localization.Away.isDomain (fun eq ↦ live (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  have : LocallyOfFiniteType (baseProjection) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType (baseRing) (Polynomial (baseRing)))))
  have : TopologicalSpace.NoetherianSpace (lineX) := inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (Polynomial (baseRing))))
  have : TopologicalSpace.NoetherianSpace (UO) := (vOpen).isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact (vOpen) := quasiCompact_of_noetherianSpace_source _
  have free : IsLocallyFreeEtaleModule Λ (L) := isLocallyFreeEtaleModule_inverseImage Λ
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) r).toRingHom))
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ χ B o)
  let full := residualProjectedLisse_of_canonicalTorsor (A := Polynomial (baseRing)) (U := (UO)) (S := Spec (.of (baseRing))) (W := W)
    k Λ χ B o r (vOpen) g j (openMap) (jt) (sign) ρ odd on
  exact originalSignedCell_integral_of_openRootComplement s a θ Q d h live closed t g square j C ρ (L) free
    sameRoots i (full i) (full (i+1))


include square live closed ρ in
/-- On the original cell it suffices to test the untwisted torsor layers
with the prime binary field, uniformly in the eventual finite algebra. -/
theorem originalSignedCell_integral_of_binaryTorsor
    (sameRoots : hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (c₀))
    (odd : ringChar k ≠ 2)
    (on : @UntwistedOpenTorsorLayers k inferInstance (ZMod 2) inferInstance (Polynomial (baseRing)) inferInstance r
      (UO) (Spec (.of (baseRing))) W (vOpen) g j (openMap)
      ((I (ZMod 2) t).obj (finiteKummerCoefficient (u) (et) (ZMod 2)))) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ (Spec (.of (baseRing))).smallEtaleTopology ((H (Spec (.of (baseRing))) i).obj
      ((derivedLowerShriek.{0,0} (baseProjection) C Λ).obj
        ((push).obj ((sing).obj ((sign) ⊗ (I Λ g).obj (L)))))) := by
  have actual := untwistedKummerTorsorLayers_of_binary k ρ r (vOpen) g j (openMap) (u) (et) t on
  exact originalSignedCell_integral_of_untwistedTorsor s a θ Q d h live closed t g square j C ρ k χ B o r sameRoots odd actual i

end Cell
end DimensionGrowth.Fourier
