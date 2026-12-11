/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalOpenLayers
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationAdditiveModel

/-! Compact integrals of the original signed cells with their arithmetic
Artin–Schreier phase on the smooth principal parameter open. -/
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

variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
  (k : Type) [Field k] [Fintype k]
local notation "quotRing" => Poly K p ⧸ Q.asIdeal
local notation "c₀" => Ideal.Quotient.mk Q.asIdeal h
local notation "baseRing" => Localization.Away (c₀)
local notation "lineX" => Spec (.of (Polynomial (baseRing)))
local notation "baseProjection" => Spec.map (CommRingCat.ofHom (Polynomial.C : baseRing →+* Polynomial (baseRing)))
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "idx" => integralSignedGraphPhaseIndices p n
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (weight) (weight)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (weight)).1
local notation "I" Λ:arg k:arg => etaleModuleInverseImage.{0,0} Λ k
local notation "Jcell" => integralSignedCellProjection s a (weight) (idx)
local notation "η" => Polynomial.mapRingHom (algebraMap (quotRing) (baseRing))
local notation "param" => Spec.map (CommRingCat.ofHom (phaseRootModelMap (MvPolynomial.map θ) Q (η)))

/-- On the indicated principal open, every specialized original cell with
the last coordinate as phase has locally constant compact cohomology.
Both relative compactifications and the finite binary coefficient algebra
may be chosen after the parameter open. -/
@[expose] def integralOriginalCellPhaseLisse : Prop :=
  ∀ [Algebra k (baseRing)] (W : Scheme.{0})
    (t : W ⟶ Spec (.of (integralSignedCellRing s (p+n+2) a (weight)))) (g : W ⟶ (lineX)),
    IsPullback t g (Jcell) (param) →
    ∀ (j : CompactificationOf (Over.mk g)) (C : CompactificationOf (Over.mk (baseProjection)))
      (Λ : Type) [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ] (_ : ZMod 2 →+* Λ)
      (χ : AddChar k Λ) (B : BigEtaleSite.{0})
      (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X)) (i : ℤ),
      let sign := (I Λ t).obj (finiteKummerCoefficient (u) (et) Λ)
      let L := affineFourierPhase k Λ χ B o (Polynomial.X : Polynomial (baseRing))
      let Kcell := (DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ W) 0).obj (sign ⊗ (I Λ g).obj L)
      IsFiniteTypeLocallyConstant Λ (Spec (.of (baseRing))).smallEtaleTopology
        ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of (baseRing)))) i).obj
          ((derivedLowerShriek.{0,0} (baseProjection) C Λ).obj ((derivedLowerShriek.{0,0} g j Λ).obj Kcell)))

/-- The original binary projection bound, finite étale roots and smooth
parameter suffice for the actual arithmetic phase integral over this open. -/
theorem originalSignedCell_integral_of_markedBoundary (d : Poly K (p+1)) (live : h ∉ Q.asIdeal)
    [Algebra.Smooth K (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))]
    (same : hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (c₀))
    (closed : integralCellClosedRootLisse p n s a θ Q d h)
    (cut : integralProjectedCellKummerLisseOn p n s a (idx) (ZMod 2) θ (phaseCylinderPrime Q) d)
    (N : ℕ) (bound : integralProjectedCell_binaryStalkBound p n s a (idx) N)
    (large : N < ringChar k) (odd : ringChar k ≠ 2) : integralOriginalCellPhaseLisse s a θ Q h k := by
  intro _ W t g square j C Λ _ _ _ ρ χ B o i
  have : IsDomain (baseRing) := Localization.Away.isDomain (fun eq ↦ live (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  let G := (componentPhaseBoundaryPolynomial Q d).map (algebraMap (quotRing) (baseRing))
  let U : (lineX).Opens := PrimeSpectrum.basicOpen G
  let cov := coverHom k (Polynomial (baseRing)) Polynomial.X
  let E : Scheme.{0} := pullback cov U.ι
  obtain ⟨q,mon,sep,div,e,pow⟩ := same
  obtain ⟨conn,model⟩ := normalizationAdditive_regularModel k K G q mon sep div pow
  have connected : ConnectedSpace E := conn
  let x := E.algClosedPoint (Classical.choice connected.toNonempty)
  let sign := (I (ZMod 2) t).obj (finiteKummerCoefficient (u) (et) (ZMod 2))
  have good := originalOpen_binaryLayers s a θ Q d h live t g square j N cut bound
  have layers := binaryTorsorLayers_of_markedCurveModel k (Polynomial.X : Polynomial (baseRing))
    U.ι g j (U.ι ≫ baseProjection) sign odd model x (fun w ↦ (good w).1)
    (fun w ↦ ((good w).2 (x.map (pullback.snd cov U.ι))).trans_lt large)
  exact originalSignedCell_integral_of_binaryTorsor s a θ Q d h live closed t g square j C ρ k χ B o
    Polynomial.X ⟨q,mon,sep,div,e,pow⟩ odd layers i

end DimensionGrowth.Fourier
