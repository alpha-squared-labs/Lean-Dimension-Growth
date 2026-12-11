/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphWeightedTower
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProperCurveInput

/-! On a locally closed support the chosen Kummer cut is supported on the
marked open at every level. The same cut on an arbitrary constructible
support may be used with any proper model of the unit chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth.ConstructiblePhaseModel
open EtaleCompactSections EndpointOrthogonality KummerSign BettiPhaseGraph EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n : ℕ} {S : Set (Vec (Alg k) n)} {u v : Vec (Alg k) n → Alg k}
    (U : ConstructiblePhaseModel (k := k) S u)
local notation "Λ" => Integral k
local notation "A" => U.unitChart
local notation "X₀" => Spec (.of (A))
local notation "O" => U.unitChartInterior
local notation "res" => etaleModuleOpenRestriction (O).ι (Λ)
local notation "J" => extensionByZero (O).ι (Λ)

@[no_expose] def unitCutCounit (h : IsOpen U.unitChartLocus) :
    U.unitChartCut ⋙ (res) ⋙ (J) ≅ U.unitChartCut := by
  let adj := extensionByZeroAdjunction (R := Λ) (O).ι
  let f := Functor.whiskerLeft U.unitChartCut adj.counit
  have each (F : AffineModules (A) (Λ)) : IsIso (f.app F) := by
    apply Fourier.openCounit_isIso (O).ι (U.unitChartCut.obj F)
    intro Ω _ _ p outside
    apply (U.unitChartCut_stalks F Ω p).2
    intro inside
    apply outside
    rw [Scheme.Opens.range_ι]
    change p default ∈ interior U.unitChartLocus
    rwa [h.interior_eq]
  exact NatIso.ofComponents (fun F ↦ asIso (f.app F)) (fun {F G} a ↦ f.naturality a) ≪≫
    Functor.rightUnitor U.unitChartCut

/-- At a fixed coefficient level the cut sheaf is extension by zero
of its original restriction, including for the signed tensor sheaf. -/
@[no_expose] def unitCutOpenLevel (h : IsOpen U.unitChartLocus) (F : AffineModules (A) (Λ)) :
    U.unitChartCut.obj F ≅ (J).obj ((res).obj F) := by
  let e := arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) (O).ι
  let restrict := (U.unitChartCut_interior F).some
  exact ((U.unitCutCounit h).app F).symm ≪≫ (J).mapIso ((e.app _).symm ≪≫ restrict ≪≫ e.app F)

variable [Fintype k] (P : ConstructiblePhaseModel (k := k) S v)
    (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
local notation "loc" => algebraMap (fourierComponentRing S) (A)
local notation "D" => signedTower (k := k) (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz)
local notation "base" => ((algebraMap (Alg k) (A)).comp (algebraMap k (Alg k))).toAlgebra

/-- On every constructible support the actual signed compact module can
be computed on any compactification of the unit chart, with the chosen
cut and every dyadic transition retained. -/
@[no_expose] def signCompactOnModel (C : TauCeti.Compactification (Spec.algebraMap (Alg k) (A)))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    letI := U.unitChart_nontrivial nz
    letI := base
    P.signCompactModule U nz odd ι ψ i ≅ (ModuleCat.extendScalars (specialize k ι ψ)).obj
      (limit ((D) ⋙ U.unitChartCut ⋙ fourierCompactModuleFunctor C.j (Λ) i)) := by
  letI := U.unitChart_nontrivial nz
  letI := base
  let D₀ := fourierIntegralLevelDiagram (k := k) (loc P.phase)
  let F := signSheaf (loc U.phase) (U.unitChartEtale odd nz) (Λ)
  let T := (D) ⋙ U.unitChartCut
  have tors (a : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj a) = 0 := by
    refine ⟨2^a.unop,pow_pos (by decide) _,coefficientAnnihilator_map U.unitChartCut ?_⟩
    exact coefficientAnnihilator_map (tensorCoefficientRight F) (fourierIntegralLevelDiagram_annihilator _ a.unop)
  exact (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso
    (compactModels_of_baseChange (U.unitCompactification odd) C T tors
      (fun q _ ↦ properBaseChange_of_curves properCurveBaseChange q)
      (fun q _ ↦ properBaseChange_of_curves properCurveBaseChange q) i).some)

end DimensionGrowth.ConstructiblePhaseModel
