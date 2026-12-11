/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOpenCompact

/-! Uniform polynomial tests for the actual transition diagrams of the
two bounded selectors in the common geometric realization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite
namespace DimensionGrowth.ConstructiblePhaseModel
open EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EtaleLinearHom FourierConstructibleCurve KummerSign
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)}
    {u v : Vec (Alg k) n → Alg k}
local notation "Λ" => Integral k
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "I" => vanishingIdeal Ω S
local notation "M" => ModuleCat.{0} (Λ)
local notation "pb" g:arg => arithmeticPullback g (M)

/-- A decided polynomial stratum keeps the whole reduction diagram,
including every transition, or has zero diagram. -/
@[expose] def decidesPhaseTower {X : Scheme.{0}} (π : X ⟶ Spec (.of (A))) (D : ℕᵒᵖ ⥤ ModSheaf X (Λ))
    (L : ModSheaf X (Λ) ⥤ ModSheaf X (Λ)) (t : Finset (Poly Ω n)) : Prop :=
  ∀ {Y : Scheme.{0}} [IsNoetherian Y] (g : Y ⟶ X),
    (∀ f ∈ t, (∀ y : Y, Ideal.Quotient.mk (I) f ∈ (π (g y)).asIdeal) ∨
      (∀ y : Y, Ideal.Quotient.mk (I) f ∉ (π (g y)).asIdeal)) →
    Nonempty (((D ⋙ L) ⋙ pb g) ≅ (D ⋙ pb g)) ∨ IsZero ((D ⋙ L) ⋙ pb g)

omit [Fintype k] in
private theorem mapped_doubleLift {X Y : Scheme.{0}} (D : ℕᵒᵖ ⥤ ModSheaf X (Λ))
    (F : ModSheaf X (Λ) ⥤ ModSheaf Y (Λ)) [F.Additive] (i : ℕ)
    (h : ∃ s, D.map (homOfLE i.le_succ).op ≫ s = (2 : ℕ) • 𝟙 _) :
    ∃ s, (D ⋙ F).map (homOfLE i.le_succ).op ≫ s = (2 : ℕ) • 𝟙 _ := by
  obtain ⟨s, hs⟩ := h
  refine ⟨F.map s, ?_⟩
  change F.map _ ≫ F.map s = _
  rw [← F.map_comp, hs, F.map_nsmul, F.map_id]
  rfl

variable (P : ConstructiblePhaseModel (k := k) S v)
local notation "base" B:arg => ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra

theorem additiveCut_boundedTower {b : ℕ} (cx : complexity S b) :
    letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI := base (A)
    ∃ t : Finset (Poly Ω n), t.card ≤ phaseSelectorBound n b ∧ (∀ f ∈ t, f.totalDegree ≤ phaseSelectorBound n b) ∧
      decidesPhaseTower (𝟙 (Spec (.of (A)))) (fourierIntegralLevelDiagram (k := k) P.phase) P.cut t := by
  let : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let := base (A)
  let D := fourierIntegralLevelDiagram (k := k) P.phase
  obtain ⟨t, count, degree, test⟩ := P.cut_bounded cx
  refine ⟨t, count, degree, fun {Y} _ g dec ↦ ?_⟩
  rcases test g dec with keep | zero
  · left
    let G := D ⋙ pb g
    let e := (arithmeticPullbackComp (M) (𝟙 Y) g).symm ≪≫ eqToIso (by rw [Category.id_comp])
    have : Surjective (𝟙 Y) := ⟨fun y ↦ ⟨y,rfl⟩⟩
    have : (pb g).Additive := (pb g).additive_of_preserves_binary_products
    exact ⟨regularTowerIso_of_etaleCover (𝟙 Y) P.phase g G (Functor.isoWhiskerLeft D e) _
      (fun i ↦ keep (D.obj (op i)))
      (fun i ↦ mapped_doubleLift D (P.cut ⋙ pb g) i (phaseLevel_doubleLift P.phase i))
      (fun i ↦ mapped_doubleLift D (pb g) i (phaseLevel_doubleLift P.phase i))⟩
  · exact .inr ((Functor.isZero_iff _).mpr fun i ↦ zero (D.obj i))

variable (U : ConstructiblePhaseModel (k := k) S u) (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
local notation "B" => U.unitChart
local notation "loc" => algebraMap (A) (B)
local notation "D" => signedTower (k := k) (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz)

theorem signedCut_boundedTower {b : ℕ} (cx : complexity S b) :
    letI := U.unitChart_nontrivial nz
    letI := base (B)
    ∃ t : Finset (Poly Ω n), t.card ≤ phaseSelectorBound n b ∧ (∀ f ∈ t, f.totalDegree ≤ phaseSelectorBound n b) ∧
      decidesPhaseTower (Spec.algebraMap (A) (B)) (D) U.unitChartCut t := by
  let := U.unitChart_nontrivial nz
  let := base (B)
  have two : (2 : Ω) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)
  obtain ⟨t, count, degree, test⟩ := U.unitChartCut_bounded cx
  refine ⟨t, count, degree, fun g dec ↦ ?_⟩
  rcases test g dec with keep | zero
  · exact .inl ⟨signedCut_restrictionTower (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz) Ω two.isUnit
      (IsLocalization.Away.algebraMap_isUnit U.phase) g U.unitChartCut keep⟩
  · exact .inr ((Functor.isZero_iff _).mpr fun i ↦ zero ((D).obj i))

end DimensionGrowth.ConstructiblePhaseModel
