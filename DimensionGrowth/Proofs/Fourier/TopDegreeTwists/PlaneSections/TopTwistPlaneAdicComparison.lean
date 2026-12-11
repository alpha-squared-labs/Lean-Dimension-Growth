/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistParameterPoints
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveHigherDegrees

/-! The specialized two-adic top group of the actual finite étale plane
chart is zero. A comparison with the trace realization in this one degree
and its cohomological dimension bound suffice for the full numerical `Claim.topDegreeTwists`. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace DimensionGrowth.PlanePhaseCover
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
attribute [local instance] finiteCoverNormalization_open
variable {k : Type} [Field k] [Fintype k] (P : Poly k 2)
  (irr : Irreducible (geometric P)) (large : (geometric P).totalDegree < ringChar k)
  (finite : planePhaseFinite (affinePlaneZeros (geometric P)))
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
set_option quotPrecheck false
local notation "G" => geometric P
local notation "K" => Alg k
local notation "D" => denominator (iterated K G)
local notation "A" => parameterChart G
local notation "u" => projection G
local notation "r" => phaseOnChart G
local notation "geom" => chart_geometry G k irr large finite

/-- The integral group-ring tower, with its actual reduction maps, followed
by extension of scalars along the original character. -/
def parameterAdicGroup (i : ℕ) : ModuleCat.{0} Coeff :=
  letI := (geom).2.1
  letI := (geom).2.2.1
  letI := (geom).2.2.2.1
  (ModuleCat.extendScalars (specialize k ι ψ)).obj
    (limit (topTwistAdicDiagram (k := k) r (u ≫ (parameterCompactification K D).j).toNormalization i))

abbrev adicSecond := parameterAdicGroup P irr large finite ι ψ 2

/-- The ordinary constant group on the normalization of the entire additive cover. -/
abbrev parameterProperGroup (n i : ℕ) :=
  letI := (geom).2.1
  letI := (geom).2.2.2.1
  properCoverCohomology (k := k) r D u n i

theorem adicHigher_zero (odd : ringChar k ≠ 2) (i : ℕ)
    (van : Subsingleton (parameterProperGroup P irr large finite 1 (i+2))) :
    IsZero (parameterAdicGroup P irr large finite ι ψ (i+2)) := by
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨nz,fin,et,dom,cov⟩ := geom
  exact topTwistCurve_adicHigher_of_proper (k := k) r D nz u i
    (properCoverCohomology_of_modTwo (k := k) r D u (i+2) van) ι ψ

theorem adicSecond_zero (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    IsZero (adicSecond P irr large finite ι ψ) := by
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k K)).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨nz,fin,et,dom,cov⟩ := geom
  exact topTwistCurve_adicSecond_vanish (k := k) r D nz u odd ι ψ nt

/-- The remaining comparison identifies the second rank with the given
geometric cohomology module. Only degrees three and four need a separate
dimension bound. -/
def ParameterAdicComparison (H : EtaleData) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (P : Poly k 2) (irr : Irreducible (geometric P)), P.totalDegree ≤ d →
      ∀ (large : (geometric P).totalDegree < ringChar k)
        (finite : planePhaseFinite (affinePlaneZeros (geometric P))) (ψ : AddChar k ℂ), ψ ≠ 1 →
        ∃ ι : Coeff →+* ℂ, H.rank (phase P) ψ 0 2 =
          Module.finrank Coeff (adicSecond P irr large finite ι ψ) ∧
          H.rank (phase P) ψ 0 3 = 0 ∧ H.rank (phase P) ψ 0 4 = 0

/-- Comparison of the three trace ranks with the groups on the original
chart and mod-two vanishing in degrees three and four on its proper cover. -/
def ParameterProperComparison (H : EtaleData) : Prop :=
  ∀ d : ℕ, ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (P : Poly k 2) (irr : Irreducible (geometric P)), P.totalDegree ≤ d →
      ∀ (large : (geometric P).totalDegree < ringChar k)
        (finite : planePhaseFinite (affinePlaneZeros (geometric P))) (ψ : AddChar k ℂ), ψ ≠ 1 →
        ∃ ι : Coeff →+* ℂ,
          (∀ i, 2 ≤ i → i ≤ 4 → H.rank (phase P) ψ 0 i =
            Module.finrank Coeff (parameterAdicGroup P irr large finite ι ψ i)) ∧
          Subsingleton (parameterProperGroup P irr large finite 1 3) ∧
          Subsingleton (parameterProperGroup P irr large finite 1 4)

theorem adicComparison_of_properComparison (H : EtaleData)
    (compare : ParameterProperComparison H) : ParameterAdicComparison H := by
  intro d
  obtain ⟨p,cmp⟩ := compare d
  refine ⟨max 2 p,?_⟩
  intro k _ _ large P irr deg small finite ψ nt
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left ..).trans_lt large)
  obtain ⟨ι,ranks,van⟩ := cmp k ((le_max_right ..).trans_lt large) P irr deg small finite ψ nt
  let : Subsingleton (parameterAdicGroup P irr small finite ι ψ 3) :=
    ModuleCat.isZero_iff_subsingleton.mp (adicHigher_zero P irr small finite ι ψ odd 1 van.1)
  let : Subsingleton (parameterAdicGroup P irr small finite ι ψ 4) :=
    ModuleCat.isZero_iff_subsingleton.mp (adicHigher_zero P irr small finite ι ψ odd 2 van.2)
  exact ⟨ι,ranks 2 (by decide) (by decide),
    (ranks 3 (by decide) (by decide)).trans Module.finrank_zero_of_subsingleton,
    (ranks 4 (by decide) (by decide)).trans Module.finrank_zero_of_subsingleton⟩

theorem topDegreeTwists_of_adicComparison (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (compare : ParameterAdicComparison H) : Claim.topDegreeTwists := by
  apply topDegreeTwists_of_parameterRanks H trace betti
  intro d
  obtain ⟨p,cmp⟩ := compare d
  refine ⟨max 2 (max p d),?_⟩
  intro k _ _ large P irr deg finite ψ nt i low high
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left ..).trans_lt large)
  have pd := (le_max_right ..).trans_lt large
  have dg : (geometric P).totalDegree ≤ d := by
    simpa only [geometric,MvPolynomial.totalDegree,MvPolynomial.support_map_of_injective _ (algebraMap k (Alg k)).injective] using deg
  have small := dg.trans_lt ((le_max_right ..).trans_lt pd)
  obtain ⟨ι,eq,h3,h4⟩ := cmp k ((le_max_left ..).trans_lt pd) P irr deg small finite ψ nt
  let : Subsingleton (adicSecond P irr small finite ι ψ) :=
    ModuleCat.isZero_iff_subsingleton.mp (adicSecond_zero P irr small finite ι ψ odd nt)
  rcases (show i=2 ∨ i=3 ∨ i=4 by omega) with rfl | rfl | rfl
  · rw [eq]; exact Module.finrank_zero_of_subsingleton
  · exact h3
  · exact h4

theorem topDegreeTwists_of_properComparison (H : EtaleData) (trace : Claim.traceAndWeights H)
    (betti : Claim.uniformBetti H) (compare : ParameterProperComparison H) : Claim.topDegreeTwists :=
  topDegreeTwists_of_adicComparison H trace betti (adicComparison_of_properComparison H compare)

end DimensionGrowth.PlanePhaseCover
