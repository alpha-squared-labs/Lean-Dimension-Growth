/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerCoverUnitSquare
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPhaseCoordinatePullback

/-! The masked additive diagram on the square-root cover of the unit chart
computes the restriction of the original cover diagram, including the maps
between its dyadic levels. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Twists
open FourierConstructibleCurve KummerSign EtaleCompactSections Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {p n m b c : ℕ} (T : Twists k p n m) (z : Vec (Alg k) p)
  (w : Vec (Alg k) m) (size : T.size b) (cover : T.kummerCover.size c) (odd : ringChar k ≠ 2)
  (pt : (T.domain z).Nonempty)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "S₀" => T.domain z
local notation "Y₀" => T.kummerCover.domain z
local notation "A" => fourierComponentRing (S₀)
local notation "B" => fourierComponentRing (Y₀)
local notation "I" => vanishingIdeal Ω (S₀)
local notation "J" => vanishingIdeal Ω (Y₀)
local notation "r" => Ideal.Quotient.mk (I) (T.phasePolynomial z w)
local notation "s" => Ideal.Quotient.mk (J) (T.kummerCover.phasePolynomial z w)
local notation "u" => Ideal.Quotient.mk (I) (T.kummerUnitPolynomial z)
local notation "L" => Localization.Away (u)
local notation "lmap" => algebraMap (A) (L)
local notation "λ₀" => Spec.algebraMap (A) (L)
local notation "π" => Spec.map (CommRingCat.ofHom (T.kummerClosurePull z).toRingHom)
local notation "h" => T.kummerUnitIntoClosure z size odd
local notation "π₀" => Spec.algebraMap (L) (Cover ((lmap) (u)))
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} (Λ))
local notation "cutL" => chartSupportCut (S₀) (λ₀)
local notation "baseL" => (((lmap).comp (algebraMap Ω (A))).comp (algebraMap k Ω)).toAlgebra
local notation "B₀" => (T.kummerClosure_nontrivial z pt).2
local notation "A₀" => (T.kummerClosure_nontrivial z pt).1
local notation "baseA" => ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
local notation "baseB" => ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra

def kummerUnit_maskedPhaseTower (live : Nontrivial (L)) :
    letI := B₀
    letI := baseB
    letI := live
    letI := baseL
    ((fourierIntegralLevelDiagram (k := k) (s) ⋙ chartSelector (Y₀) (𝟙 _) (Λ)) ⋙ pb (h)) ≅
      ((fourierIntegralLevelDiagram (k := k) ((lmap) (r)) ⋙ pb (π₀)) ⋙ ((cutL).pull (π₀)).selector (Λ)) := by
  letI := B₀
  letI := baseB
  letI := live
  letI := baseL
  letI := A₀
  letI := baseA
  let Bdiag := fourierIntegralLevelDiagram (k := k) (s)
  let Adiag := fourierIntegralLevelDiagram (k := k) (r)
  let Ldiag := fourierIntegralLevelDiagram (k := k) ((lmap) (r))
  let e := T.kummerClosure_maskedIntegralTower z w size cover odd pt
  let cut := chartSelector (S₀) (𝟙 _) (Λ)
  let square : pb (π) ⋙ pb (h) ≅ pb (λ₀) ⋙ pb (π₀) :=
    (arithmeticPullbackComp (ModuleCat.{0} (Λ)) (h) (π)).symm ≪≫
    eqToIso (congrArg (fun a ↦ arithmeticPullback a (ModuleCat.{0} (Λ))) (T.kummerUnitIntoClosure_square z size odd).w) ≪≫
    arithmeticPullbackComp (ModuleCat.{0} (Λ)) (π₀) (λ₀)
  let sel := EndpointOrthogonality.chartSelector_openMapIso (Λ) (S₀) (S₀) (T.baseFibre_complexity size z)
    (T.baseFibre_complexity size z) (𝟙 _) (λ₀) (λ₀) (λ₀).isOpenEmbedding.isOpenMap rfl
  let phase : Adiag ⋙ pb (λ₀) ≅ Ldiag :=
    EndpointOrthogonality.phaseCoordinatePullback (k := k) (lmap) (fun _ ↦ rfl) (r) _ rfl
  let unit : (Adiag ⋙ cut) ⋙ pb (λ₀) ≅ Ldiag ⋙ (cutL).selector (Λ) :=
    Functor.isoWhiskerLeft Adiag sel ≪≫ (Functor.associator Adiag (pb (λ₀)) ((cutL).selector (Λ))).symm ≪≫ Functor.isoWhiskerRight phase ((cutL).selector (Λ))
  exact Functor.isoWhiskerRight e.symm (pb (h)) ≪≫
    Functor.isoWhiskerLeft (Adiag ⋙ cut) square ≪≫ Functor.isoWhiskerRight unit (pb (π₀)) ≪≫
    Functor.isoWhiskerLeft Ldiag ((cutL).selectorBaseChange (π₀) (Λ))

end DimensionGrowth.Twists
