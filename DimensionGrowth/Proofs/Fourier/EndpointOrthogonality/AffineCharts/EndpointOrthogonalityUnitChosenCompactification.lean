/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitAbsoluteSpecialization
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModelTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityChosenCompactComparison
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator

/-! Absolute compact vanishing for a prescribed unit-chart model, at the
original integral reductions and after any nontrivial character. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [CommRing A] [Nontrivial A] [Algebra k A] (r : A) {u : Spec (.of A) ⟶ Spec (.of K)}
  (C V : TauCeti.Compactification u)

/-- The specialized integral compact module of a phase on a specified model. -/
abbrev phaseModelModule (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :=
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
    (limit (fourierIntegralLevelDiagram (k := k) r ⋙ fourierCompactModuleFunctor C.j (Integral k) d))

/-- A comparison in each precision transports the fixed-action vanishing
through the actual coefficient limit. -/
theorem phaseModelModule_zero_of_towers
    (hc : CompactModelTower K C.p) (hv : CompactModelTower K V.p) (fixed : RegularPhaseFixed (k := k) r V)
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) : IsZero (phaseModelModule r C d ι ψ) := by
  let T := fourierIntegralLevelDiagram (k := k) r
  obtain ⟨e⟩ := towerModels_compactGroups C.p C.j T (fun z ↦ ⟨2^z.unop, pow_pos (by decide) _,
    fourierIntegralLevelDiagram_annihilator (k := k) r z.unop⟩) V.p V.j
    (C.obj.ι_π.trans V.obj.ι_π.symm) hc hv d
  exact (regularPhase_absoluteSpecialization r V fixed d ι ψ nt).of_iso
    ((ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e))

/-- The proper base change input gives vanishing on any prescribed model. -/
theorem phaseModelModule_zero_of_baseChange
    (bc : ∀ {X Y : Scheme.{0}} (q : X ⟶ Y) [IsProper q],
      Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} q) (fixed : RegularPhaseFixed (k := k) r V)
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) : IsZero (phaseModelModule r C d ι ψ) := by
  let T := fourierIntegralLevelDiagram (k := k) r
  obtain ⟨e⟩ := compactModels_of_baseChange C V T (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,
    fourierIntegralLevelDiagram_annihilator (k := k) r z.unop⟩) (fun q _ ↦ bc q) (fun q _ ↦ bc q) d
  exact (regularPhase_absoluteSpecialization r V fixed d ι ψ nt).of_iso
    ((ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e))

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option maxHeartbeats 450000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2)) (odd : ringChar k ≠ 2) (i : Fin f)
local notation "Ω" => Alg k
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "s" => Spec.map (CommRingCat.ofHom ((chartMap (U)).comp MvPolynomial.C))
local notation "v" => freeChartProjection (U) f
local notation "P" => MvPolynomial.map (chartMap (U)) (E.freeVariablePolynomial h l)
include odd in
/-- Every prescribed tower model of the unit chart has zero specialized
compact cohomology in every degree. -/
theorem unitChart_towerCompact_specialization [Nontrivial (chartRing (U))]
    (C : TauCeti.Compactification ((v) ≫ (s))) (tower : CompactModelTower Ω C.p)
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero (phaseModelModule (k := k) (K := Ω) (A := Poly (chartRing (U)) f) (u := (v) ≫ (s)) (P) C d ι ψ) := by
  obtain ⟨V,good,fixed⟩ := E.unitChart_absoluteTower_action h l D odd i
  exact phaseModelModule_zero_of_towers (k := k) (K := Ω) (A := Poly (chartRing (U)) f) (u := (v) ≫ (s)) (P) C V tower good fixed d ι ψ nt

include odd in
/-- The same conclusion for an arbitrary prescribed compactification,
assuming Tag 095T for proper morphisms. -/
theorem unitChart_chosenCompact_of_baseChange [Nontrivial (chartRing (U))]
    (C : TauCeti.Compactification ((v) ≫ (s)))
    (bc : ∀ {X Y : Scheme.{0}} (q : X ⟶ Y) [IsProper q],
      Stacks.EtaleCohomology.CohomologyCommutesWithBaseChange.{0,0} q)
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero (phaseModelModule (k := k) (K := Ω) (A := Poly (chartRing (U)) f) (u := (v) ≫ (s)) (P) C d ι ψ) := by
  obtain ⟨V,fixed⟩ := E.unitChart_absoluteRegular_action h l D odd i
  exact phaseModelModule_zero_of_baseChange (k := k) (K := Ω) (A := Poly (chartRing (U)) f) (u := (v) ≫ (s)) (P) C V bc fixed d ι ψ nt

end DimensionGrowth.Endpoint
