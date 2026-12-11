/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalConstructibleIncidence
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterTreeProjection

/-! On the schematic incidence, the original relative top is the actual
residual phase with the restricted parameter selector, at all precisions. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality Deligne EtaleLinearHom EtaleCompactSections FourierConstructibleCurve
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (size : ∃ b, complexity E.openSet b)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "S" => E.originalScalarDomain h pair
local notation "T" => E.scalarZeroSection ⁻¹' (S)
local notation "Q" => fourierComponentRing (S)
variable (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)] (den : D.inequations=[])
    (eqs : chartEquations D=vanishingIdeal (Alg k) (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair))
local notation "P" => geometric (E.originalScalarPolynomial h l)
local notation "phase" => MvPolynomial.map (chartMap D) (E.freeVariablePolynomial h l)
local notation "bs" => Spec.map (CommRingCat.ofHom (chartMap D))
local notation "tree" => (canonicalSupportCut Ω (T) (2+n+1)).pull (bs)
local notation "π" => freeChartProjection D f
local notation "F" => fourierIntegralLevelDiagram (k:=k) (phase)
local notation "L" => ((tree).pull (π)).selector (Λ)
local notation "inc" => affineIncidenceInclusion D (E.freeCoefficientPolynomial h l)

local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "parameterInc" => affineIncidenceParameterInclusion D (E.freeCoefficientPolynomial h l)
local notation "closedProjection" => freeChartProjection (Z) f
local notation "closedTower" => fourierIntegralLevelDiagram (k:=k)
  (MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l))
local notation "resTree" => (((tree).pull (parameterInc)).pull (closedProjection)).selector (Λ)


local notation "baseCut" => ((tree).pull (parameterInc)).selector (Λ)
local notation "residual" => fourierIntegralLevelDiagram (k:=k) (chartMap (Z) (E.scalarSlicePolynomial h l 0))

include den eqs in
/-- Integrate the free directions and retain the original parameter mask on
the residual Artin–Schreier character, on the actual closed incidence. -/
theorem originalScalarCompact_restrictedResidual (pt : (S).Nonempty) [Nontrivial (chartRing (Z))]
    (C : TauCeti.Compactification (affineChartStructuralMap D f)) (odd : ringChar k≠2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ≠1) (q : ℕ) :
    letI : Algebra Ω (chartRing (Z)) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ∀ (V : TauCeti.Compactification (Spec.algebraMap Ω (chartRing (Z)))),
    Nonempty (E.originalScalarCompactModule h l pair size odd ι ψ (2*f+q) ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
        (((residual) ⋙ (baseCut)) ⋙ fourierCompactModuleFunctor V.j (Λ) q))) := by
  let : Algebra Ω (chartRing (Z)) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  intro V
  let A := freeSpaceLineModel Ω (chartRing (Z)) f
  let cut := (tree).pull (parameterInc)
  let c := compactHigherParameterTree (closedProjection) A (Λ) (closedTower)
    (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,fourierIntegralLevelDiagram_annihilator (k:=k) _ z.unop⟩) cut (2*f)
  let e := c ≪≫ Functor.isoWhiskerRight (E.closedIncidence_topSheafTower h l D) (baseCut)
  exact ⟨(E.originalScalarCompact_shiftToTop h l pair size D den eqs pt C odd ι ψ nt q V).some ≪≫
    (ModuleCat.extendScalars _).mapIso (lim.mapIso (Functor.isoWhiskerRight e _))⟩

end DimensionGrowth.Endpoint
