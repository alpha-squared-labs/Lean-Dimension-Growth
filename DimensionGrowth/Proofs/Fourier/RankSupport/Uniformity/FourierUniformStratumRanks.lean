/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphStratumSum
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphStratumSum
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiBoundedPhaseTowers
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricConstructibleTopSupport
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCharacterSummand
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleDenseInterior
import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerTopSupport

/-! A single family of source strata controls every additive frequency
on a constructible domain. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite Module
namespace DimensionGrowth.Twists
open scoped Classical
open EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EtaleLinearHom FourierConstructibleCurve ConstructiblePhaseModel
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ} (T : Twists k p n m)
    (size : T.size b) (z : Vec (Alg k) p) (pt : (T.domain z).Nonempty)
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing (T.domain z)
local notation "V" => Spec (.of (A))
local notation "Λ" => Integral k
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} (Λ))
local notation "model" w:arg => T.constructiblePhaseModel size z w pt

private theorem retainsTower {Y : Scheme.{0}} [IsNoetherian Y] {R : Type} [CommRing R] [Nontrivial R]
    [Algebra k R] (r : R) (g : Y ⟶ Spec (.of R)) (L : ModSheaf (Spec (.of R)) (Λ) ⥤ ModSheaf (Spec (.of R)) (Λ))
    [L.Additive] (keep : ∀ F, Nonempty ((pb g).obj (L.obj F) ≅ (pb g).obj F)) :
    Nonempty (((fourierIntegralLevelDiagram (k := k) r ⋙ L) ⋙ pb g) ≅ fourierIntegralLevelDiagram (k := k) r ⋙ pb g) := by
  let D := fourierIntegralLevelDiagram (k := k) r
  let G := D ⋙ pb g
  let e := (arithmeticPullbackComp (ModuleCat.{0} (Λ)) (𝟙 Y) g).symm ≪≫ eqToIso (by rw [Category.id_comp])
  have : (pb g).Additive := (pb g).additive_of_preserves_binary_products
  have : Surjective (𝟙 Y) := ⟨fun y ↦ ⟨y,rfl⟩⟩
  exact ⟨regularTowerIso_of_etaleCover (𝟙 Y) r g G (Functor.isoWhiskerLeft D e) _
    (fun i ↦ keep (D.obj (op i))) (fun i ↦ mapped_doubleLift D (L ⋙ pb g) i (phaseLevel_doubleLift r i))
      (fun i ↦ mapped_doubleLift D (pb g) i (phaseLevel_doubleLift r i))⟩

/-- The shared pure-additive rank equals the constructible compact module
also in dimensions zero and one, where the rank uses an open curve model. -/
theorem constructibleDomain_rank_eq (base : EtaleData) (odd : ringChar k ≠ 2)
    (unit : ∀ y ∈ T.domain z, eval (Fin.append z y) (geometric T.unit) = 1)
    (w : Vec Ω m) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) d = finrank Coeff ((model w).compactModule odd ι ψ d) := by
  let cx := Exists.intro b (T.baseFibre_complexity size z)
  have one y hy := (T.kummerUnitPolynomial_eval z y).trans (unit y hy)
  rw [T.geometricRanks_of_unit_onDomain size z w odd ι ψ d base one]
  let P := polynomialConstructibleModel (T.domain z) (T.phasePolynomial z w) cx pt
  rw [Subsingleton.elim (model w) P]
  exact (geometricPolynomialCompactModule_onConstructibleModel _ _ cx pt odd ι ψ d).some.toLinearEquiv.finrank_eq

/-- On a nonempty constructible pure-additive domain, the shared rank in each
degree is bounded by the sum of the uncut ranks of its admitted strata. The
polynomial tests and their accepted profiles are independent of the frequency. -/
theorem uniformStratumRankSum (base : EtaleData) (odd : ringChar k ≠ 2)
    (unit : ∀ y ∈ T.domain z, eval (Fin.append z y) (geometric T.unit) = 1) :
    letI := Deligne.phaseCoordinateRing_nontrivial (model 0)
    letI := Deligne.geometricTwo_neZero odd
    letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
    ∃ (t : Finset (Poly Ω n)) (zs : Finset (Finset (Poly Ω n))),
      t.card ≤ b*b + phaseSelectorBound n b ∧ (∀ f ∈ t, f.totalDegree ≤ max b (phaseSelectorBound n b)) ∧
      zs ⊆ t.powerset ∧ (∀ y, y ∈ T.domain z ↔ zeroPattern t y ∈ zs) ∧ ∀ (w : Vec Ω m) d ι ψ,
      let P := model w
      let C := (fourierAmbientCoverModel (k := k) (K := Ω) P.phase).base
      let W := polynomialTestOpens (T.domain z) (𝟙 (V)) t
      (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) d ≤ ∑ v : Fin t.card → Bool,
        if polynomialVanishingProfile t v ∈ zs then uncutStratumRank W C (fourierIntegralLevelDiagram (k := k) P.phase) v d ι ψ else 0 := by
  classical
  let := Deligne.phaseCoordinateRing_nontrivial (model 0)
  let := Deligne.geometricTwo_neZero odd
  let := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
  have cx := T.baseFibre_complexity size z
  obtain ⟨u,nu,du,test⟩ := (model 0).cut_bounded cx
  obtain ⟨t,zs,sub,num,deg,inside,_,rule⟩ := boundedRefinedPatterns cx u nu du
  refine ⟨t,zs,num,deg,inside,rule,fun w d ι ψ ↦ ?_⟩
  let P := model w
  let C := (fourierAmbientCoverModel (k := k) (K := Ω) P.phase).base
  let W := polynomialTestOpens (T.domain z) (𝟙 (V)) t
  let D := fourierIntegralLevelDiagram (k := k) P.phase
  have same : P.cut = (model 0).cut := rfl
  rw [T.constructibleDomain_rank_eq size z pt base odd unit]
  apply (P.compactModule_patternRank odd W d ι ψ).trans
  apply Finset.sum_le_sum
  intro v _
  let s := testStratumImmersion W v
  have : IsNoetherian (testStratum W v) := inferInstance
  have dec (f) (hf : f ∈ t) (y : testStratum W v) :
      Ideal.Quotient.mk (vanishingIdeal Ω (T.domain z)) f ∈ (s y).asIdeal ↔ f ∈ polynomialVanishingProfile t v := by
    rw [← (polynomialStratum_pattern (T.domain z) (𝟙 (V)) t v).2 y]
    change _ ↔ f ∈ t.filter _
    rw [Finset.mem_filter,and_iff_right hf]
    rfl
  by_cases ok : polynomialVanishingProfile t v ∈ zs
  · rw [ite_eq_left ok]
    apply patternRank_le_uncutStratum W C D P.cut v _ d ι ψ
    rcases test s (fun f hf ↦ by
      by_cases on : f ∈ polynomialVanishingProfile t v
      · exact .inl fun y ↦ (dec f (sub hf) y).mpr on
      · exact .inr fun y ↦ mt (dec f (sub hf) y).mp on) with keep | zero
    · exact .inl (retainsTower P.phase s P.cut (same ▸ keep))
    · exact .inr ((Functor.isZero_iff _).mpr fun i ↦ same ▸ zero (D.obj i))
  · rw [ite_eq_right ok]
    apply (patternRank_zero_of_stratum W C D P.cut v _ d ι ψ).le
    apply pullbackZeroOff D P.cut P.locus P.cut_stalks s
    intro y
    rw [P.locus_eq_schemeDomain cx,primePattern_domain _ t cx zs inside rule]
    change primePattern _ t (s y) ∉ zs
    exact fun h ↦ ok ((polynomialStratum_pattern (T.domain z) (𝟙 (V)) t v).2 y ▸ h)

end DimensionGrowth.Twists
