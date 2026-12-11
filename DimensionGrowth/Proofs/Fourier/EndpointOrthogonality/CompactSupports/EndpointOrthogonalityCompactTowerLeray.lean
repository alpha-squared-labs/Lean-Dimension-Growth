/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceDerivedTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition

/-! Following the closed incidence integration by a parameter projection.
All comparisons here are natural in the precision of the coefficient. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X B Z : Scheme.{0}} {p : X ⟶ B} (C : TauCeti.Compactification p)
    (q : B ⟶ Z) (Λ : Type) [CommRing Λ]
    {J : Type*} [Category* J] (T : J ⥤ ModSheaf X Λ) (G : J ⥤ ModSheaf B Λ) (n : ℕ)
local notation "Sg" S:arg i:arg => DerivedCategory.Plus.singleFunctor (ModSheaf S Λ) i
local notation "H" S:arg i:arg => DerivedCategory.Plus.homologyFunctor (ModSheaf S Λ) i
local notation "R" a:arg => (push a Λ).rightDerivedFunctorPlus

/-- Relative Leray with the coefficient transitions and the geometric
degree shift, before imposing any properness condition on the parameter. -/
@[no_expose] def compactTower_compositeHigher
    (e : T ⋙ chartCompactImage C Λ ≅ G ⋙ Sg B n) (i : ℕ) :
    T ⋙ extensionByZero C.j Λ ⋙ (push (C.p ≫ q) Λ).rightDerived (n+i) ≅
      G ⋙ (push q Λ).rightDerived i := by
  let L := T ⋙ extensionByZero C.j Λ
  let M := L ⋙ Sg C.Xbar 0
  let D := R q
  let a : M ⋙ (R (C.p ≫ q)) ≅ (G ⋙ Sg B n) ⋙ D :=
    Functor.isoWhiskerLeft M (compactParameterDerivedComp C.p q Λ) ≪≫
      (Functor.associator M _ D).symm ≪≫ Functor.isoWhiskerRight e D
  let s := (DerivedCategory.Plus.singleFunctors (ModSheaf B Λ)).shiftIso (-(n : ℤ)) n 0 (by omega)
  let b : (G ⋙ Sg B n) ⋙ D ≅ ((G ⋙ Sg B 0) ⋙ D) ⋙ shiftFunctor _ (-(n : ℤ)) :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft G s.symm) D ≪≫
      Functor.isoWhiskerLeft (G ⋙ Sg B 0) (D.commShiftIso (-(n : ℤ)))
  let h := (DerivedCategory.Plus.homologyFunctor (ModSheaf Z Λ) 0).shiftIso (-(n : ℤ)) (n+i : ℕ) i (by omega)
  let c : (M ⋙ (R (C.p ≫ q))) ⋙ (H Z (n+i : ℕ)) ≅ G ⋙ (push q Λ).rightDerivedPlus i :=
    Functor.isoWhiskerRight (a ≪≫ b) _ ≪≫ Functor.isoWhiskerLeft ((G ⋙ Sg B 0) ⋙ D) h
  exact Functor.isoWhiskerLeft L (Stacks.DerivedIndexing.rightDerivedIso (push (C.p ≫ q) Λ) (n+i)) ≪≫
    c ≪≫ Functor.isoWhiskerLeft G (Stacks.DerivedIndexing.rightDerivedIso (push q Λ) i).symm

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections EtaleBaseChange ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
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

/-- The full tower of higher direct images on any further parameter target:
degree `2*f+i` on the original compactified source equals degree `i` for the
residual phase on the closed chart. -/
@[no_expose] def closedIncidence_compositeHigherTower {Y : Scheme.{0}} (q : (B) ⟶ Y) (i : ℕ) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    fourierIntegralLevelDiagram (k := k) (P) ⋙ extensionByZero (C).j (Λ) ⋙
        (push ((C).p ≫ q) (Λ)).rightDerived (2*f+i) ≅
      fourierIntegralLevelDiagram (k := k) (r) ⋙ (push q (Λ)).rightDerived i := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact compactTower_compositeHigher (C) q (Λ) _ _ (2*f) (E.closedIncidence_derivedSheafTower h l D) i

end DimensionGrowth.Endpoint
