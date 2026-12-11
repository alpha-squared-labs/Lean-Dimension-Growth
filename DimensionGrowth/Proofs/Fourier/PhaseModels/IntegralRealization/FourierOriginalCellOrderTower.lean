/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCellDirectImage
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks
import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryPhaseProjection

/-! Every precision of the original character-order coefficient on the
affine cells of the marked parameter, and their geometric fibre ranks. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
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

local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

variable (localOn : integralOriginalCellPhaseLisse s a θ Q h k)
  [Algebra k (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))]
  {T : Type} [CommRing T] [Nontrivial T] [Algebra k T]
  (t : integralSignedCellRing s (p+n+2) a (integralSignedGraphWeightIndex p n) →+* T)
  (g : Polynomial (Localization.Away (Ideal.Quotient.mk Q.asIdeal h)) →ₐ[k] T)
  (square : IsPullback (sp t) (sp g.toRingHom)
    (integralSignedCellProjection s a (integralSignedGraphWeightIndex p n) (integralSignedGraphPhaseIndices p n))
    (Spec.map (CommRingCat.ofHom (phaseRootModelMap (MvPolynomial.map θ) Q
      (Polynomial.mapRingHom (algebraMap _ (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))))))))
  (J : CompactificationOf (Over.mk (Spec.map (CommRingCat.ofHom g.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (Polynomial.C : Localization.Away (Ideal.Quotient.mk Q.asIdeal h) →+* _)))))
  (B : BigEtaleSite.{0}) (hB : B.Contains (Spec (.of (Localization.Away (Ideal.Quotient.mk Q.asIdeal h)))))
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "src" => integralSignedCellRing s (p+n+2) a (weight)
local notation "π" => (sp g.toRingHom) ≫ baseProjection
local notation "V" => B.obj _ hB
local notation "Lₙ" j:arg => characterOrderLevel ι ψ ((j:ℕ)+1)
local notation "et'" => (KummerSign.cover_finiteEtale (t (u)) ((integralSignedCell_units s (p+n+2) a (weight)).2.map t)
  (by simpa only [map_ofNat] using (integralSignedCell_units s (p+n+2) a (weight)).1.map t)).1

include localOn square odd in
/-- All positive dyadic precisions of the original character order are
lisse on the same parameter open and on any parameter pullback. -/
theorem integralOriginalCellPhaseLisse.allPrecisions {Z : Scheme.{0}} (w : Z ⟶ (V).obj) :
    ∀ j : ℕ, ∀ i : ℤ, IsFiniteTypeLocallyConstant (Lₙ j) Z.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (Lₙ j) w).obj
        (signedOrderCompactCohomology (t (u)) (et') (g Polynomial.X) B (V) (π) J ι ψ j i)) := by
  let o := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  have : IsNoetherianRing (characterOrderLevel ι ψ 1) := isNoetherian_of_finite _ _
  let red := (orderLevelMap ι ψ 1).comp (modPow k 1)
  apply signedOrder_allPrecisions_afterInverseImage ι ψ (t (u)) (et') (g Polynomial.X) B (V) (π) J
    ((integralSignedCell_units s (p+n+2) a (weight)).2.map t) odd w
  intro i
  exact Katz.finiteTypeLisse_inverseImage w _ _ (integralOriginalCellPhaseLisse.affineSigned s a θ Q h k localOn
    (firstCharacterOrderBinaryMap ι ψ) (originalOrderCharacter ι ψ 0) B o red t g square (et') J i)

include localOn square odd in
/-- The genuine integral compact-order ranks agree at arbitrary geometric
points of any connected parameter pullback. -/
theorem integralOriginalCellPhaseLisse.geometricRanks (Z : B.Scheme) [ConnectedSpace Z.obj]
    (w : Z.obj ⟶ (V).obj) (x y : GeometricPoint Z.obj) (i : ℤ) :
    geometricSignedFibreRank ι (t (u)) (et') (g Polynomial.X) B (V) (π) J ψ (x.map w) i =
      geometricSignedFibreRank ι (t (u)) (et') (g Polynomial.X) B (V) (π) J ψ (y.map w) i := by
  have := integralSignedCellProjection_finitePresentation s a (weight) (idx)
  have : LocallyOfFinitePresentation (sp g.toRingHom) :=
    MorphismProperty.of_isPullback (P:=@LocallyOfFinitePresentation) square inferInstance
  have : LocallyOfFinitePresentation (baseProjection) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finitePresentation_algebraMap.mpr (inferInstanceAs (Algebra.FinitePresentation (baseRing) (Polynomial (baseRing)))))
  exact signedStratum_fibreOrderRank_eq ι ψ (t (u)) (et') (g Polynomial.X) B (V) (π) J Z w i
    (fun j ↦ integralOriginalCellPhaseLisse.allPrecisions s a θ Q h k localOn t g square J B hB ι ψ odd w j i) x y

end DimensionGrowth.Fourier
