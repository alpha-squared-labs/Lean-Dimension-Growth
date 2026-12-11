/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactHigherRestriction
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagram

/-! The integral diagram on the closed chart, before choosing generators
compatible with the maps on its top group. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom EtaleBaseChange ArtinSchreierTwist
open ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "P" => MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l)
local notation "L" a:arg => Level k a
local notation "χ" a:arg => universal k (ZMod (2^a))
local notation "G" a:arg => levelSheaf (r) (finiteEtale_fibre k _ (r)).1 a
local notation "T" => fourierIntegralLevelDiagram (k := k) (P)
local notation "C" => freeSpaceLineModel (Alg k) (R) f
local notation "Λ" => Integral k
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

/-- The only surviving term at each level of the actual integral diagram
is the residual Artin–Schreier module with its integral group-ring action. -/
@[no_expose] def closedIncidence_integralLevel_top (a : ℕ) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ((T) ⋙ chartCompactHigherImage (C) (Λ) (2*f)).obj ⟨a⟩ ≅
      (restrictCoeff (B) (modPow k a)).obj (G a) := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  have := finite_level k a
  let F := E.freeChartCharacter h l (Z) (L a) (χ a)
  let c := E.closedIncidenceFreeSpace_binaryModuleShift h l D a (χ a)
  let T' := DerivedCategory.Plus.homologyFunctor (ModSheaf (B) (L a)) (2*f : ℕ)
  let e := (Deligne.boundedRightDerivedIso (push (C).p (L a)) _ (2*f)).symm ≪≫
    T'.mapIso c ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (2*f : ℕ)).app (G a)
  exact ((compactHigherRestrictCoefficients (modPow k a) (C) (2*f)).app F).symm ≪≫
    (restrictCoeff (B) (modPow k a)).mapIso e

/-- In degrees different from twice the free rank the entire compact-image
diagram over the integral group ring is zero, including its transition maps. -/
theorem closedIncidence_integralDiagram_off (d : ℕ) (off : d ≠ 2*f) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    IsZero ((T) ⋙ chartCompactHigherImage (C) (Λ) d) := by
  let : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  apply ((T) ⋙ chartCompactHigherImage (C) (Λ) d).isZero_iff.mpr
  intro b
  let a := b.unop
  have := finite_level k a
  let F := E.freeChartCharacter h l (Z) (L a) (χ a)
  let c := E.closedIncidenceFreeSpace_binaryModuleShift h l D a (χ a)
  let T' := DerivedCategory.Plus.homologyFunctor (ModSheaf (B) (L a)) d
  let e := (Deligne.boundedRightDerivedIso (push (C).p (L a)) _ d).symm ≪≫ T'.mapIso c
  let S := (DerivedCategory.Plus.singleFunctor (ModSheaf (B) (L a)) (2*f : ℕ)).obj (G a)
  have zero : IsZero (T'.obj S) := by
    by_cases lt : d < 2*f
    · exact DerivedCategory.Plus.isZero_homology_of_isGE S (2*f : ℕ) d (by omega)
    · exact DerivedCategory.Plus.isZero_homology_of_isLE S (2*f : ℕ) d (by omega)
  exact ((restrictCoeff (B) (modPow k a)).map_isZero (zero.of_iso e)).of_iso
    ((compactHigherRestrictCoefficients (modPow k a) (C) d).app F).symm

end DimensionGrowth.Endpoint
