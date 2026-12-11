/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiCoordinateEstimate
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteEquationDescent
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalitySchematicPivotBoundary
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseAxisCompact
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiReducedPatternPresentation

/-! Nilpotents in the defining equations do not change the specialized
compact ranks of either coordinate twist. The same equation list, with
its original degree bound, may be used before reduction. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality ConstructiblePhaseModel FourierConstructibleCurve
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K : Type} [Field K] {m : ℕ} (F : Finset (Poly K m))

abbrev equationReduction := Ideal.Quotient.factorₐ K (equationIdeal F).le_radical
abbrev rawCoordinate (i : Fin m) : equationRing F := Ideal.Quotient.mk _ (X i)

theorem equationReduction_surjective :
    Function.Surjective (PrimeSpectrum.comap (equationReduction F).toRingHom) :=
  reduction_comap_surjective (equationIdeal F)

theorem equationReduction_isUnit (x : equationRing F) : IsUnit ((equationReduction F) x) ↔ IsUnit x := by
  refine ⟨fun unit ↦ ?_,fun h ↦ h.map _⟩
  by_contra nonunit
  obtain ⟨M,maximal,hx⟩ := exists_max_ideal_of_mem_nonunits nonunit
  let p : PrimeSpectrum (equationRing F) := ⟨M,maximal.isPrime⟩
  obtain ⟨q,eq⟩ := equationReduction_surjective F p
  exact q.asIdeal.notMem_of_isUnit unit (show x ∈ (PrimeSpectrum.comap _ q).asIdeal from eq.symm ▸ hx)

variable {k : Type} [Field k] [Fintype k]
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "base" A:arg => ((algebraMap Ω A).comp (algebraMap k Ω)).toAlgebra
local notation "pb" s:arg => arithmeticPullback s (ModuleCat.{0} (Λ))

/-- Compact rank is invariant under the surjective closed reduction on
the affine source, also on independently chosen compactifications. -/
theorem coordinateRank_under_reduction (F : Finset (Poly Ω m))
    (C : TauCeti.Compactification (Spec.algebraMap Ω (equationRing F)))
    (C' : TauCeti.Compactification (Spec.algebraMap Ω (reducedEquationRing F)))
    (T : ℕᵒᵖ ⥤ ModSheaf (Spec (.of (equationRing F))) (Λ))
    (T' : ℕᵒᵖ ⥤ ModSheaf (Spec (.of (reducedEquationRing F))) (Λ))
    (cmp : T ⋙ pb (Spec.map (CommRingCat.ofHom (equationReduction F).toRingHom)) ≅ T')
    (ann : ∀ a, ∃ n : ℕ, 0 < n ∧ n • 𝟙 (T'.obj a) = 0) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    compactTowerRank C.j T ι ψ d = compactTowerRank C'.j T' ι ψ d := by
  let s := Spec.map (CommRingCat.ofHom (equationReduction F).toRingHom)
  have : IsClosedImmersion s := IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (equationIdeal F).le_radical)
  have allPoints (x : Spec (.of (equationRing F))) : x ∈ Set.range s ↔ ∀ O ∈ ([] : List (Spec (.of (equationRing F))).Opens), x ∉ O := by
    exact ⟨fun _ O h ↦ (List.not_mem_nil h).elim,fun _ ↦ equationReduction_surjective F x⟩
  let B := affineStratumCompactification C s (scalarMap_over (equationReduction F))
  let e := schematicPivotBoundaryCohomology s C.j [] allPoints T d
  let mod := (compactModels_of_baseChange B C' T' ann
    (fun q _ ↦ properBaseChange_of_curves properCurveBaseChange q)
    (fun q _ ↦ properBaseChange_of_curves properCurveBaseChange q) d).some
  let eq : T ⋙ fourierCompactModuleFunctor C.j (Λ) d ≅ T' ⋙ fourierCompactModuleFunctor C'.j (Λ) d :=
    e ≪≫ Functor.isoWhiskerRight cmp (fourierCompactModuleFunctor B.j (Λ) d) ≪≫ mod
  exact ((ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso eq)).toLinearEquiv.finrank_eq

/-- The two specialized rank bounds on a single displayed scheme. -/
def EquationCoordinateBound (F : Finset (Poly Ω m)) (H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
    ∀ [Nontrivial (equationRing F)],
    letI := base (equationRing F)
    ∀ (C : TauCeti.Compactification (Spec.algebraMap Ω (equationRing F)))
      (i : Fin m) (ds : Finset ℕ),
      (∑ d ∈ ds, compactTowerRank C.j (fourierIntegralLevelDiagram (k := k) (rawCoordinate F i)) ι ψ d) ≤ H ∧
      ∀ (j : Fin m), IsUnit (rawCoordinate F j) → ∀ et : Algebra.Etale _ (Cover (rawCoordinate F j)),
        (∑ d ∈ ds, compactTowerRank C.j (signedTower (k := k) (rawCoordinate F i) (rawCoordinate F j) et) ι ψ d) ≤ H

/-- The affine input with bounded equation count and degrees. -/
def AffineEquationCoordinateBound (m r e H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
  ∀ (F : Finset (Poly Ω m)), F.card ≤ r → (∀ p ∈ F, p.totalDegree ≤ e) → EquationCoordinateBound F H ι ψ

theorem reducedCoordinateBound_of_affineEquations (m r e H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (bound : AffineEquationCoordinateBound m r e H ι ψ) :
    ReducedCoordinateBound m r e H ι ψ := by
  classical
  intro F num deg ne C' i ds
  let A := equationRing F
  let R := reducedEquationRing F
  let φ := equationReduction F
  let s := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let : Nontrivial A := φ.toRingHom.domain_nontrivial
  let := base A
  let := base R
  let C := (finiteTypeAffine_hasCompactification Ω A).some
  obtain ⟨add,sign⟩ := bound F num deg C i ds
  have compare {T : ℕᵒᵖ ⥤ ModSheaf (Spec (.of A)) (Λ)} {T' : ℕᵒᵖ ⥤ ModSheaf (Spec (.of R)) (Λ)}
      (cmp : T ⋙ pb s ≅ T') (ann : ∀ a, ∃ n : ℕ, 0 < n ∧ n • 𝟙 (T'.obj a) = 0) :
      (∑ d ∈ ds, compactTowerRank C'.j T' ι ψ d) = ∑ d ∈ ds, compactTowerRank C.j T ι ψ d :=
    Finset.sum_congr rfl fun d _ ↦ (coordinateRank_under_reduction F C C' T T' cmp ann ι ψ d).symm
  constructor
  · exact (compare (additiveCoordinatesTower φ s rfl (rawCoordinate F i) (equationCoordinate F i) rfl)
      (fun a ↦ ⟨2^a.unop,pow_pos (by decide) _,fourierIntegralLevelDiagram_annihilator _ a.unop⟩)).trans_le add
  · intro j unit et'
    have unit₀ := (equationReduction_isUnit F (rawCoordinate F j)).mp unit
    have two : IsUnit (2 : A) := by
      simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k A)
    let et := (cover_finiteEtale _ unit₀ two).1
    let cmp := signedCoordinatesTower φ s rfl (rawCoordinate F i) (rawCoordinate F j)
      (equationCoordinate F i) (equationCoordinate F j) rfl rfl et et'
    let L := signSheaf (equationCoordinate F j) et' (Λ)
    exact (compare cmp (fun a ↦ ⟨2^a.unop,pow_pos (by decide) _,
      coefficientAnnihilator_map (tensorCoefficientRight L) (fourierIntegralLevelDiagram_annihilator _ a.unop)⟩)).trans_le
      (sign j unit₀ et)

end DimensionGrowth.BettiPhaseGraph
