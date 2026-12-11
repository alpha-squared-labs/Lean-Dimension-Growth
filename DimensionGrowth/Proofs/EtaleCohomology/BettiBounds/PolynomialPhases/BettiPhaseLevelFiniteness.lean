/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiOpenPieceFiniteness
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOpenCompact

/-! Finite compact groups for the two original cut coefficient towers,
with arbitrary constructible support, on any chosen compactification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
namespace DimensionGrowth.ConstructiblePhaseModel
open BettiPhaseGraph EndpointOrthogonality EtaleCompactSections KummerSign FourierConstructibleCurve
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)}
    {u v : Vec (Alg k) n → Alg k} (P : ConstructiblePhaseModel (k := k) S v)
local notation "Λ" => Integral k
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "base" B:arg => ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra

/-- At a given level and degree both the full compact group of the actual
additive cut and the open term at every cut of its compactification are finite. -/
theorem additiveCompactLevel_finite (C : TauCeti.Compactification (Spec.algebraMap Ω (A))) (a d : ℕ) :
    letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI := base (A)
    let F := P.cut.obj ((fourierIntegralLevelDiagram (k := k) P.phase).obj (op a))
    Finite ((fourierCompactModuleFunctor C.j (Λ) d).obj F) ∧ ∀ U : C.Xbar.Opens,
      Finite (moduleCohomology (openLocalization U.ι ((extensionByZero C.j (Λ)).obj F)).X₁ d) := by
  let : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let := base (A)
  have : LocallyOfFiniteType (Spec.algebraMap Ω (A)) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω (A)))
  let F := (fourierIntegralLevelDiagram (k := k) P.phase).obj (op a)
  have : Finite ↑(regularLevelModule k a) := finite_level k a
  have lc : F.IsLocallyConstantIn _ (fun E : ModuleCat.{0} (Λ) ↦ Finite E) :=
    (regularLevel_locallyConstant (k := k) P.phase a).mono fun _ ⟨e⟩ ↦ Finite.of_injective _ e.toLinearEquiv.injective
  have ann := fourierIntegralLevelDiagram_annihilator (k := k) P.phase a
  exact ⟨compactFinite_of_finiteCut C P.cut P.cut_finite F lc 2 a ann d,
    fun U ↦ finiteCut_openCompact C P.cut P.cut_finite F lc 2 a ann U d⟩

variable (U : ConstructiblePhaseModel (k := k) S u) (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
local notation "B" => U.unitChart
local notation "loc" => algebraMap (A) (B)
local notation "D" => signedTower (k := k) (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz)

/-- The quadratic sign may vary on the support. At each precision all
compact groups of its chosen cut on the unit chart, and all open terms
of the compact localization sequence, are finite. -/
theorem signedCompactLevel_finite (C : TauCeti.Compactification (Spec.algebraMap Ω (B))) (a d : ℕ) :
    letI := U.unitChart_nontrivial nz
    letI := base (B)
    let F := U.unitChartCut.obj ((D).obj (op a))
    Finite ((fourierCompactModuleFunctor C.j (Λ) d).obj F) ∧ ∀ W : C.Xbar.Opens,
      Finite (moduleCohomology (openLocalization W.ι ((extensionByZero C.j (Λ)).obj F)).X₁ d) := by
  let := U.unitChart_nontrivial nz
  let := base (B)
  have : Algebra.FiniteType Ω (B) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : LocallyOfFiniteType (Spec.algebraMap Ω (B)) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω (B)))
  have nz₂ : (2 : Ω) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)
  have two := nz₂.isUnit
  let F := (D).obj (op a)
  have : Finite ↑(regularLevelModule k a) := finite_level k a
  have lc : F.IsLocallyConstantIn _ (fun E : ModuleCat.{0} (Λ) ↦ Finite E) :=
    (signedLevel_locallyConstant (k := k) (loc P.phase) Ω two (loc U.phase) (U.unitChartEtale odd nz)
      (IsLocalization.Away.algebraMap_isUnit U.phase) a).mono fun _ ⟨e⟩ ↦ Finite.of_injective _ e.toLinearEquiv.injective
  have ann : 2^a • 𝟙 F = 0 := coefficientAnnihilator_map
    (tensorCoefficientRight (signSheaf (loc U.phase) (U.unitChartEtale odd nz) (Λ)))
    (fourierIntegralLevelDiagram_annihilator (k := k) (loc P.phase) a)
  exact ⟨compactFinite_of_finiteCut C U.unitChartCut U.unitChartCut_finite F lc 2 a ann d,
    fun W ↦ finiteCut_openCompact C U.unitChartCut U.unitChartCut_finite F lc 2 a ann W d⟩

end DimensionGrowth.ConstructiblePhaseModel
