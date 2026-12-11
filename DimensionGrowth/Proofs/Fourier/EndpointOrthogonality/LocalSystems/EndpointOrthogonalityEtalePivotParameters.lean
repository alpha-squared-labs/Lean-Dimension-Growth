/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleCompactConcentration
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitFreeSpaceRegularAction
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityIteratedCompactGroups
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineIncidenceTower

/-! Relative closed and unit computations over arbitrary étale parameter
schemes, including the full inverse image of a nonaffine parameter open. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
    {B S : Scheme.{0}} {f : Spec (.of A) ⟶ B} (C : TauCeti.Compactification f) (j : S ⟶ B) [Etale j]
local notation "L" m:arg => Level k m
local notation "F" m:arg => levelSheaf r (finiteEtale_fibre k A r).1 m

/-- Every deck scalar still acts as the identity on every compact higher
image of the actual unit coefficient after étale restriction of the base. -/
theorem regularPhaseFixed_etale (fixed : RegularPhaseFixed (k := k) r C) (m d : ℕ) (z : k) :
    universal k (ZMod (2^m)) z • 𝟙 ((chartCompactHigherImage (C.baseChange j) (L m) d).obj
      ((arithmeticPullback (pullback.fst f j) (ModuleCat.{0} (L m))).obj (F m))) = 𝟙 _ := by
  let P := arithmeticPullback j (ModuleCat.{0} (L m))
  have : P.Linear (L m) := arithmeticModulePullback_linear j (L m)
  have h := congrArg P.map (fixed m d z)
  rw [Functor.map_smul,P.map_id] at h
  exact fixedScalarUnderIso ((etaleCompactHigherIso C j (L m) d).app (F m)) _ h

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2))
local notation "Ω" => Alg k
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "A" => chartRing (Z)
local notation "π" => freeChartProjection (Z) f
local notation "C" => freeSpaceLineModel Ω (A) f
local notation "Λ" => Integral k
local notation "T" => fourierIntegralLevelDiagram (k := k) (MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l))
local notation "residual" => fourierIntegralLevelDiagram (k := k) (chartMap (Z) (E.scalarSlicePolynomial h l 0))

/-- Over every étale parameter scheme of the actual closed chart, the compact
image of the restricted phase diagram is the restricted residual diagram in
degree twice the free dimension. The new parameter scheme may be nonaffine. -/
@[no_expose] def closedIncidence_etaleParameterShift [Nontrivial (A)] [NeZero (2 : Ω)]
    {S : Scheme.{0}} (j : S ⟶ Spec (.of (A))) [Etale j] :
    letI : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ((T) ⋙ arithmeticPullback (pullback.fst (π) j) (ModuleCat.{0} (Λ))) ⋙ chartCompactImage ((C).baseChange j) (Λ) ≅
      ((residual) ⋙ arithmeticPullback j (ModuleCat.{0} (Λ))) ⋙ DerivedCategory.Plus.singleFunctor (ModSheaf S (Λ)) (2*f : ℕ) := by
  let : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact etaleCompactConcentration (C) j (Λ) (T) (residual) (2*f) (E.closedIncidence_topSheafTower h l D)
    (E.closedIncidence_integralDiagram_off h l D)

/-- Taking compact cohomology on the new parameter scheme gives the same
shift on the iterated groups with the original precision maps. -/
@[no_expose] def closedIncidence_etaleIteratedGroups [Nontrivial (A)] [NeZero (2 : Ω)]
    {S : Scheme.{0}} (j : S ⟶ Spec (.of (A))) [Etale j] (s : S ⟶ Spec (.of Ω))
    (V : CompactificationOf (Over.mk s)) (q : ℤ) :
    letI : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    (((T) ⋙ arithmeticPullback (pullback.fst (π) j) (ModuleCat.{0} (Λ))) ⋙ liftedSingle (Λ) _ ⋙
      derivedLowerShriek.{0,0} _ (stacksCompactification ((C).baseChange j)) (Λ)) ⋙
        compactlySupportedCohomologyGroup.{0,0} Ω s V (Λ) ((2*f : ℕ)+q) ≅
      ((residual) ⋙ arithmeticPullback j (ModuleCat.{0} (Λ))) ⋙ liftedSingle (Λ) S ⋙
        compactlySupportedCohomologyGroup.{0,0} Ω s V (Λ) q := by
  let : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact iteratedCompactGroups ((C).baseChange j) s V (Λ) _ _ _ q (E.closedIncidence_etaleParameterShift h l D j)

/-- Restricting the coefficient diagram directly from the original affine
chart gives the same relative result on the whole new parameter scheme. -/
@[no_expose] def originalIncidence_etaleParameterShift [Nontrivial (chartRing D)] [Nontrivial (A)] [NeZero (2 : Ω)]
    {S : Scheme.{0}} (j : S ⟶ Spec (.of (A))) [Etale j] :
    letI : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ((fourierIntegralLevelDiagram (k := k) (MvPolynomial.map (chartMap D) (E.freeVariablePolynomial h l)) ⋙
      arithmeticPullback (affineIncidenceInclusion D (E.freeCoefficientPolynomial h l)) (ModuleCat.{0} (Λ))) ⋙
      arithmeticPullback (pullback.fst (π) j) (ModuleCat.{0} (Λ))) ⋙ chartCompactImage ((C).baseChange j) (Λ) ≅
      ((residual) ⋙ arithmeticPullback j (ModuleCat.{0} (Λ))) ⋙ DerivedCategory.Plus.singleFunctor (ModSheaf S (Λ)) (2*f : ℕ) := by
  let : Algebra Ω (A) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact Functor.isoWhiskerRight (Functor.isoWhiskerRight (E.affineIncidencePhaseTower h l D)
    (arithmeticPullback (pullback.fst (π) j) (ModuleCat.{0} (Λ)))) (chartCompactImage ((C).baseChange j) (Λ)) ≪≫
    E.closedIncidence_etaleParameterShift h l D j

variable (i : Fin f)
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "pU" => freeChartProjection (U) f
local notation "rU" => MvPolynomial.map (chartMap (U)) (E.freeVariablePolynomial h l)

/-- A single relative model of the first-unit chart gives trivial deck
scalars on all higher images over all étale parameter schemes at once. -/
theorem unitChart_etaleParameterFixed [Nontrivial (chartRing (U))] (odd : ringChar k ≠ 2) :
    ∃ V : TauCeti.Compactification (pU), ∀ {S : Scheme.{0}} (j : S ⟶ Spec (.of (chartRing (U))))
      [Etale j] (m d : ℕ) (z : k), universal k (ZMod (2^m)) z • 𝟙
        ((chartCompactHigherImage (V.baseChange j) (Level k m) d).obj
          ((arithmeticPullback (pullback.fst (pU) j) (ModuleCat.{0} (Level k m))).obj
            (levelSheaf (rU) (ArtinSchreierTwist.finiteEtale_fibre k _ (rU)).1 m))) = 𝟙 _ := by
  obtain ⟨V,fixed⟩ := E.unitChart_freeSpaceRegular_action h l D odd i
  exact ⟨V,fun j _ m d z ↦ regularPhaseFixed_etale (rU) V j fixed m d z⟩

end DimensionGrowth.Endpoint
