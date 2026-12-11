/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalMarkedIntegral
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierNativeCellCoefficient

/-! Direct compact images on the original parameter component, with the
arithmetic coefficient on each affine realization of the cell. -/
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

local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "H" Λ:arg i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of (baseRing)))) i

variable (localOn : integralOriginalCellPhaseLisse s a θ Q h k)
  [Algebra k (Localization.Away (Ideal.Quotient.mk Q.asIdeal h))]
  {Λ : Type} [CommRing Λ] [Finite Λ] [IsNoetherianRing Λ] (ρ : ZMod 2 →+* Λ) (χ : AddChar k Λ)
  (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "phase" => affineFourierPhase k Λ χ B o (Polynomial.X : Polynomial (baseRing))

include localOn ρ in
/-- One compactification of the composite suffices. Both spaces and the
finite-type conditions needed in shriek composition follow from the
given cartesian square of the original projected cell. -/
theorem integralOriginalCellPhaseLisse.directImage {W : Scheme.{0}}
    (t : W ⟶ Spec (.of (integralSignedCellRing s (p+n+2) a (weight)))) (g : W ⟶ (lineX))
    (square : IsPullback t g (Jcell) (param))
    (J : CompactificationOf (Over.mk (g ≫ baseProjection))) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ (Spec (.of (baseRing))).smallEtaleTopology
      (PhasePair.relativeCompactCohomology Λ (g ≫ baseProjection) J
        ((I Λ t).obj (finiteKummerCoefficient (u) (et) Λ) ⊗ (I Λ g).obj (phase)) i) := by
  have := integralSignedCellProjection_finitePresentation s a (weight) (idx)
  have : LocallyOfFiniteType g := MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType) square inferInstance
  have : IsAffineHom g := MorphismProperty.of_isPullback (P:=@IsAffineHom) square inferInstance
  have : IsAffine W := isAffine_of_isAffineHom g
  have : LocallyOfFiniteType (baseProjection) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType (baseRing) (Polynomial (baseRing)))))
  let j := (integralProjectedCellCompactification p n s a (idx)).baseChange square
  let C := (hasCompactification_of_compactSpace_quasiSeparatedSpace (baseProjection)).choose
  let F := (I Λ t).obj (finiteKummerCoefficient (u) (et) Λ) ⊗ (I Λ g).obj (phase)
  let N := (DerivedCategory.Plus.singleFunctor _ 0).obj F
  let e := (isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ g (baseProjection) j C J)).app N
  exact isFiniteTypeLocallyConstant_congr _ _ ((H Λ i).mapIso e.symm) (localOn W t g square j C Λ ρ χ B o i)

include localOn ρ B o in
/-- In affine coordinates the sheaf is the scalar-reduced original
integral quadratic sign tensored with the given arithmetic character.
The compactification is that of the single original parameter map. -/
theorem integralOriginalCellPhaseLisse.affineSigned {T D : Type} [CommRing T] [Nontrivial T] [Algebra k T]
    [CommRing D] (red : D →+* Λ) (t : integralSignedCellRing s (p+n+2) a (weight) →+* T)
    (g : Polynomial (baseRing) →ₐ[k] T) (square : IsPullback (sp t) (sp g.toRingHom) (Jcell) (param))
    (et' : Algebra.Etale T (KummerSign.Cover (t (u))))
    (J : CompactificationOf (Over.mk ((sp g.toRingHom) ≫ baseProjection))) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ (Spec (.of (baseRing))).smallEtaleTopology
      (PhasePair.relativeCompactCohomology Λ ((sp g.toRingHom) ≫ baseProjection) J
        (finiteEtaleSignedCoefficient red (t (u)) et' (g Polynomial.X) χ) i) := by
  let e := finiteSigned_cellCoefficientIso red t (u) (et) et' (g Polynomial.X) χ B o ≪≫
    (Iso.refl _ ⊗ᵢ (affineFourierPhase_pullback k Λ χ B o g Polynomial.X).symm)
  let F := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of T))) 0 ⋙
    derivedLowerShriek.{0,0} ((sp g.toRingHom) ≫ baseProjection) J Λ ⋙ (H Λ i)
  exact isFiniteTypeLocallyConstant_congr _ _ (F.mapIso e.symm)
    (integralOriginalCellPhaseLisse.directImage s a θ Q h k localOn ρ χ B o (sp t) (sp g.toRingHom) square J i)

end DimensionGrowth.Fourier
