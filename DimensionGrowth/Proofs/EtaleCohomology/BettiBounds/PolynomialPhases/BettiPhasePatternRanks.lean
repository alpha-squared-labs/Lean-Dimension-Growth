/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseCompactExcision
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternCompactExcision

/-! Pattern rank inequalities for the additive and signed compact modules
used in the shared geometric realization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Opposite MvPolynomial
namespace DimensionGrowth.ConstructiblePhaseModel
open BettiPhaseGraph EndpointOrthogonality EtaleLinearHom EtaleCompactSections KummerSign FourierConstructibleCurve
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k

private theorem regularLevelPatterns {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    {f : X ⟶ Spec (.of K)} [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (C : TauCeti.Compactification f) (D : ℕᵒᵖ ⥤ ModSheaf X (Λ))
    (L : ModSheaf X (Λ) ⥤ ModSheaf X (Λ)) [L.Additive] (cut : FourierFiniteCut L) (S : Set X)
    (supp : ∀ F, FourierConstructibleStalks S F (L.obj F))
    (lc : ∀ a : ℕ, (D.obj (op a)).IsLocallyConstantIn _ (fun E ↦ Nonempty (E ≅ regularLevelModule k a)))
    (lift : ∀ a : ℕ, ∃ s, D.map (homOfLE a.le_succ).op ≫ s = (2:ℕ) • 𝟙 _)
    (ann : ∀ a : ℕ, 2^a • 𝟙 (D.obj (op a)) = 0)
    {m : ℕ} (W : Fin m → X.Opens) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    finrank Coeff (cutCompactModule C D L d ι ψ) ≤
      ∑ v : Fin m → Bool, finrank Coeff (cutCompactModule C D (patternCut W v L) d ι ψ) := by
  apply patternCompactRank_le_sum C D _ (fun i ↦ ann i.unop) W L cut (regularOrZero_cut D L S supp lc lift)
  intro i
  have : Finite ↑(regularLevelModule k i.unop) := finite_level k _
  exact (lc i.unop).mono fun _ ⟨e⟩ ↦ Finite.of_injective _ e.toLinearEquiv.injective

variable {n m : ℕ} {S : Set (Vec (Alg k) n)} {u v : Vec (Alg k) n → Alg k}
    (P : ConstructiblePhaseModel (k := k) S v)
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "base" B:arg => ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra

/-- Every degree of the additive compact module is bounded by the sum
over the actual compact modules cut out by the test profiles. -/
theorem compactModule_patternRank (odd : ringChar k ≠ 2) (W : Fin m → (Spec (.of (A))).Opens)
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
    letI := base (A)
    let C := (fourierAmbientCoverModel (k := k) (K := Ω) P.phase).base
    finrank Coeff (P.compactModule odd ι ψ d) ≤ ∑ v : Fin m → Bool,
      finrank Coeff (cutCompactModule C (fourierIntegralLevelDiagram (k := k) P.phase) (patternCut W v P.cut) d ι ψ) := by
  let : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let := base (A)
  intro C
  have : LocallyOfFiniteType (Spec.algebraMap Ω (A)) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω (A)))
  exact regularLevelPatterns C _ P.cut P.cut_finite P.locus P.cut_stalks (regularLevel_locallyConstant P.phase)
    (phaseLevel_doubleLift P.phase) (fourierIntegralLevelDiagram_annihilator P.phase) W d ι ψ

variable (U : ConstructiblePhaseModel (k := k) S u) (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
local notation "B" => U.unitChart
local notation "loc" => algebraMap (A) (B)
local notation "D" => signedTower (k := k) (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz)

/-- The same inequality applies to the original quadratic twist, with
any test opens on the unit chart and any additive character. -/
theorem signCompactModule_patternRank (W : Fin m → (Spec (.of (B))).Opens)
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI := U.unitChart_nontrivial nz
    letI := base (B)
    finrank Coeff (P.signCompactModule U nz odd ι ψ d) ≤ ∑ v : Fin m → Bool,
      finrank Coeff (cutCompactModule (U.unitCompactification odd) (D) (patternCut W v U.unitChartCut) d ι ψ) := by
  let := U.unitChart_nontrivial nz
  let := base (B)
  have : Algebra.FiniteType Ω (B) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : LocallyOfFiniteType (Spec.algebraMap Ω (B)) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType Ω (B)))
  have two : (2 : Ω) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)
  let T := tensorCoefficientRight (signSheaf (loc U.phase) (U.unitChartEtale odd nz) (Λ))
  apply regularLevelPatterns (U.unitCompactification odd) (D) U.unitChartCut U.unitChartCut_finite U.unitChartLocus
    U.unitChartCut_stalks (signedLevel_locallyConstant (loc P.phase) Ω two.isUnit (loc U.phase) (U.unitChartEtale odd nz)
      (IsLocalization.Away.algebraMap_isUnit U.phase)) _ (fun a ↦ coefficientAnnihilator_map T
        (fourierIntegralLevelDiagram_annihilator (loc P.phase) a)) W d ι ψ
  intro a
  obtain ⟨s,hs⟩ := phaseLevel_doubleLift (k := k) (loc P.phase) a
  refine ⟨T.map s,?_⟩
  change T.map ((fourierIntegralLevelDiagram (k := k) (loc P.phase)).map (homOfLE a.le_succ).op) ≫ T.map s = _
  rw [← T.map_comp,hs,T.map_nsmul,T.map_id]
  rfl

end DimensionGrowth.ConstructiblePhaseModel
