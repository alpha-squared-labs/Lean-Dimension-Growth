/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityDerivedCompactImageLift

/-! Absolute compact cohomology of the closed-parameter tower obtained by
relative free-space integration, with an arbitrary compactification of the
parameter scheme. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X B : Scheme.{0}} {p : X ⟶ B} (C : TauCeti.Compactification p)
  (s : B ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk s)) (R : Type) [CommRing R]
local notation "Sm" Z:arg d:arg => DerivedCategory.Plus.singleFunctor (ModSheaf Z R) d
local notation "Bg" d:arg => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R B) d

/-- A relative single-degree calculation shifts the cohomological degree
of the outer compact groups, with all coefficient transitions. -/
@[no_expose] def iteratedCompactGroups {J : Type*} [Category* J] (D : J ⥤ ModSheaf X R)
    (G : J ⥤ ModSheaf B R) (n i : ℤ) (e : D ⋙ chartCompactImage C R ≅ G ⋙ (Sm B n)) :
    (D ⋙ liftedSingle R X ⋙ derivedLowerShriek.{0,0} p (stacksCompactification C) R) ⋙
        compactlySupportedCohomologyGroup.{0,0} k s j R (n+i) ≅
      G ⋙ liftedSingle R B ⋙ compactlySupportedCohomologyGroup.{0,0} k s j R i := by
  let L := G ⋙ sheafCompose B.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)
  let Q := compactlySupportedCohomology.{0,0} k s j R
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R)
  let a := compactDerivedTowerShift C R D G n e
  let b := (DerivedCategory.Plus.singleFunctors (EtaleModules.{0,0} R B)).shiftIso (-n) n 0 (by omega)
  let h := (H 0).shiftIso (-n) (n+i) i (by omega)
  let c : (L ⋙ (Bg n)) ⋙ Q ≅ ((L ⋙ (Bg 0)) ⋙ Q) ⋙ shiftFunctor _ (-n) :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft L b.symm) Q ≪≫
      Functor.isoWhiskerLeft (L ⋙ (Bg 0)) (Q.commShiftIso (-n))
  exact Functor.isoWhiskerRight a (Q ⋙ H (n+i)) ≪≫ Functor.isoWhiskerRight c (H (n+i)) ≪≫
    Functor.isoWhiskerLeft ((L ⋙ (Bg 0)) ⋙ Q) h

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "P" => MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l)
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "C" => freeSpaceLineModel (Alg k) (R) f
local notation "Λ" => Integral k
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

/-- With compact supports also on the closed incidence parameter scheme,
degree `2*f+i` of the iterated compact tower equals degree `i` of the residual tower. -/
@[no_expose] def closedIncidence_iteratedCompactGroups
    (s : (B) ⟶ Spec (.of (Alg k))) (j : CompactificationOf (Over.mk s)) (i : ℤ) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    (fourierIntegralLevelDiagram (k := k) (P) ⋙ liftedSingle (Λ) _ ⋙
        derivedLowerShriek.{0,0} _ (stacksCompactification (C)) (Λ)) ⋙
        compactlySupportedCohomologyGroup.{0,0} (Alg k) s j (Λ) ((2*f : ℕ)+i) ≅
      fourierIntegralLevelDiagram (k := k) (r) ⋙ liftedSingle (Λ) (B) ⋙
        compactlySupportedCohomologyGroup.{0,0} (Alg k) s j (Λ) i := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact iteratedCompactGroups (C) s j (Λ) _ _ _ i (E.closedIncidence_derivedSheafTower h l D)

end DimensionGrowth.Endpoint
