/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationIntegralCell
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCellOrderTower

/-! The original character-order tower on an affine cell after scaling its
phase by a varying unit. The source, compactification and sign are fixed at
every precision and degree. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k K : Type} [Field k] [Fintype k] [Field K] {b p n : ℕ} (s : IntegralPatternFormat b)
    (a : Finset (Fin s.1.val)) (θ : IntegralPatternRing (p+n+2) b s →+* K)
    (Q : PrimeSpectrum (Poly K p)) {S : Type} [CommRing S] [Algebra k S]
    (β : (Poly K p ⧸ Q.asIdeal) →+* S) (c : Sˣ)
    (localOn : scaledOriginalCellLisse (k:=k) s a θ Q β c)
    {T : Type} [CommRing T] [Nontrivial T] [Algebra k T]
    (t : integralSignedCellRing s (p+n+2) a (integralSignedGraphWeightIndex p n) →+* T)
    (g : Polynomial S →ₐ[k] T)
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "idx" => integralSignedGraphPhaseIndices p n
local notation "u" => integralSignedCellCoordinate s (p+n+2) a (weight) (weight)
local notation "et" => (integralSignedCell_quadraticCover s (p+n+2) a (weight)).1
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
local notation "proj" => Spec.algebraMap S (Polynomial S)
local notation "src" => sp g.toRingHom
local notation "π" => (src) ≫ (proj)
local notation "ph" => Polynomial.C (c:S)*Polynomial.X
local notation "pr" => g (ph)
local notation "et'" => (KummerSign.cover_finiteEtale (t (u)) ((integralSignedCell_units s (p+n+2) a (weight)).2.map t)
  (by simpa only [map_ofNat] using (integralSignedCell_units s (p+n+2) a (weight)).1.map t)).1
variable (J : CompactificationOf (Over.mk (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.algebraMap S (Polynomial S))))
    (B : BigEtaleSite.{0}) (hB : B.Contains (Spec (.of S))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "V" => B.obj _ hB
local notation "Rₙ" j:arg => characterOrderLevel ι ψ ((j:ℕ)+1)

include localOn in
/-- On every parameter pullback all positive precisions and all degrees
of the actual scaled integral are finite-type locally constant. -/
theorem scaledCell_allPrecisions (odd : ringChar k ≠ 2) (square : IsPullback (sp t) (src)
    (integralSignedCellProjection s a (weight) (idx))
    (sp (phaseRootModelMap (MvPolynomial.map θ) Q (Polynomial.mapRingHom β))))
    {Z : Scheme.{0}} (w : Z ⟶ (V).obj) : ∀ j : ℕ, ∀ i : ℤ,
    IsFiniteTypeLocallyConstant (Rₙ j) Z.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (Rₙ j) w).obj (signedOrderCompactCohomology
        (t (u)) (et') (pr) B (V) (π) J ι ψ j i)) := by
  have := integralSignedCellProjection_finitePresentation s a (weight) (idx)
  have : LocallyOfFiniteType (src) := MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType) square inferInstance
  have : LocallyOfFiniteType (proj) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType S (Polynomial S))))
  let j := (integralProjectedCellCompactification p n s a (idx)).baseChange square
  let C := (hasCompactification_of_compactSpace_quasiSeparatedSpace (proj)).choose
  let Λ := characterOrderLevel ι ψ 1
  have : IsNoetherianRing Λ := isNoetherian_of_finite _ _
  let χ := originalOrderCharacter ι ψ 0
  let red := (orderLevelMap ι ψ 1).comp (modPow k 1)
  let o := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  let e := finiteSigned_cellCoefficientIso red t (u) (et) (et') (pr) χ B o ≪≫
    (Iso.refl _ ⊗ᵢ (affineFourierPhase_pullback k Λ χ B o g (ph)).symm)
  apply signedOrder_allPrecisions_afterInverseImage ι ψ (t (u)) (et') (pr) B (V) (π) J
    ((integralSignedCell_units s (p+n+2) a (weight)).2.map t) odd w
  intro i
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of S))) i
  let Qh := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} (π) J Λ ⋙ H
  let M := (etaleModuleInverseImage.{0,0} Λ (sp t)).obj (finiteKummerCoefficient (u) (et) Λ) ⊗
    (etaleModuleInverseImage.{0,0} Λ (src)).obj (affineFourierPhase k Λ χ B o (ph))
  let cmp := (isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ (src) (proj) j C J)).app
    ((DerivedCategory.Plus.singleFunctor _ 0).obj M)
  apply Katz.finiteTypeLisse_inverseImage
  exact isFiniteTypeLocallyConstant_congr _ _ ((H.mapIso cmp.symm) ≪≫ Qh.mapIso e.symm)
    (localOn _ (sp t) (src) square j C Λ (firstCharacterOrderBinaryMap ι ψ) χ B o i)
end DimensionGrowth.Fourier
