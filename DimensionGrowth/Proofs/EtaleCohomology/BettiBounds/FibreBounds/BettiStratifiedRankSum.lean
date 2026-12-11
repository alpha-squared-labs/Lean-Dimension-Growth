/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPatternStratumCompact
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTestStrata

/-! Aggregate compact ranks on the locally closed test subschemes.
A single bound on their uncut rank sums incurs only the number of profiles. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k K : Type} [Field k] [Fintype k] [Field K] {X : Scheme.{0}} {f : X ⟶ Spec (.of K)}
variable {m : ℕ} (W : Fin m → X.Opens) (C : TauCeti.Compactification f)
    (D : ℕᵒᵖ ⥤ ModSheaf X (Integral k)) (L : ModSheaf X (Integral k) ⥤ ModSheaf X (Integral k))
local notation "Λ" => Integral k
local notation "s" v:arg => testStratumImmersion W v
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} (Λ))
variable [TopologicalSpace.NoetherianSpace X]

private instance stratumQC (v : Fin m → Bool) : QuasiCompact (s v ≫ C.j) := by
  have : TopologicalSpace.NoetherianSpace (testStratum W v) :=
    (IsPreimmersion.isEmbedding (s v)).isInducing.noetherianSpace
  exact quasiCompact_of_noetherianSpace_source _

/-- Rank computed before the original support cut, on the intrinsic
compactification of an individual test stratum. -/
def uncutStratumRank (v : Fin m → Bool) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : ℕ :=
  finrank Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj
    (limit ((D ⋙ pb (s v)) ⋙ fourierCompactModuleFunctor (s v ≫ C.j).toImage (Λ) d)))

theorem patternRank_zero_of_stratum (v : Fin m → Bool) (z : IsZero ((D ⋙ L) ⋙ pb (s v)))
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    finrank Coeff (cutCompactModule C D (patternCut W v L) d ι ψ) = 0 := by
  let S := ModuleCat.extendScalars (specialize k ι ψ)
  let H := fourierCompactModuleFunctor (s v ≫ C.j).toImage (Λ) d
  let T := ((D ⋙ L) ⋙ pb (s v)) ⋙ H
  let e := patternStratumCompact C.j (s v) W v (testStratum_range W v) D L d
  have zT : IsZero T := (Functor.isZero_iff _).mpr fun a ↦ H.map_isZero ((Functor.isZero_iff _).mp z a)
  have zero := S.map_isZero ((limit.isLimit T).isZero_pt zT)
  have orig : IsZero (cutCompactModule C D (patternCut W v L) d ι ψ) := zero.of_iso (S.mapIso (lim.mapIso e))
  have : Subsingleton (cutCompactModule C D (patternCut W v L) d ι ψ) := ModuleCat.isZero_iff_subsingleton.mp orig
  exact finrank_zero_of_subsingleton

/-- When the original cut retains the tower or vanishes on every
stratum, the original leaf rank is at most the uncut stratum rank. -/
theorem patternRank_le_uncutStratum (v : Fin m → Bool)
    (dec : Nonempty (((D ⋙ L) ⋙ pb (s v)) ≅ D ⋙ pb (s v)) ∨ IsZero ((D ⋙ L) ⋙ pb (s v)))
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    finrank Coeff (cutCompactModule C D (patternCut W v L) d ι ψ) ≤ uncutStratumRank W C D v d ι ψ := by
  let S := ModuleCat.extendScalars (specialize k ι ψ)
  let H := fourierCompactModuleFunctor (s v ≫ C.j).toImage (Λ) d
  let e := patternStratumCompact C.j (s v) W v (testStratum_range W v) D L d
  rcases dec with q | z
  · exact (S.mapIso (lim.mapIso (e ≪≫ Functor.isoWhiskerRight q.some H))).toLinearEquiv.finrank_eq.le
  · exact (patternRank_zero_of_stratum W C D L v z d ι ψ).trans_le (Nat.zero_le _)

/-- The whole rank sum is bounded by the sum of the intrinsic uncut
rank sums, with no numerical bound on any of the strata as input. -/
theorem compactSum_le_uncutSum (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (degs : Finset ℕ)
    (excision : ∀ d ∈ degs, finrank Coeff (cutCompactModule C D L d ι ψ) ≤
      ∑ v : Fin m → Bool, finrank Coeff (cutCompactModule C D (patternCut W v L) d ι ψ))
    (dec : ∀ v, Nonempty (((D ⋙ L) ⋙ pb (s v)) ≅ D ⋙ pb (s v)) ∨ IsZero ((D ⋙ L) ⋙ pb (s v)))
    : ∑ d ∈ degs, finrank Coeff (cutCompactModule C D L d ι ψ) ≤
        ∑ v, ∑ d ∈ degs, uncutStratumRank W C D v d ι ψ := by
  classical
  calc
    _ ≤ ∑ d ∈ degs, ∑ v, uncutStratumRank W C D v d ι ψ := Finset.sum_le_sum fun d hd ↦
      (excision d hd).trans (Finset.sum_le_sum fun v _ ↦ patternRank_le_uncutStratum W C D L v (dec v) d ι ψ)
    _ = ∑ v, ∑ d ∈ degs, uncutStratumRank W C D v d ι ψ := Finset.sum_comm

/-- A uniform estimate for the sum on each uncut stratum bounds the sum
on the original module, over the same finite set of degrees. -/
theorem compactSum_le_testCount_mul (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (degs : Finset ℕ)
    (excision : ∀ d ∈ degs, finrank Coeff (cutCompactModule C D L d ι ψ) ≤
      ∑ v : Fin m → Bool, finrank Coeff (cutCompactModule C D (patternCut W v L) d ι ψ))
    (dec : ∀ v, Nonempty (((D ⋙ L) ⋙ pb (s v)) ≅ D ⋙ pb (s v)) ∨ IsZero ((D ⋙ L) ⋙ pb (s v)))
    (B : ℕ) (bound : ∀ v, ∑ d ∈ degs, uncutStratumRank W C D v d ι ψ ≤ B) :
    ∑ d ∈ degs, finrank Coeff (cutCompactModule C D L d ι ψ) ≤ 2^m * B := by
  classical
  apply (compactSum_le_uncutSum W C D L ι ψ degs excision dec).trans
  calc
    (∑ v, ∑ d ∈ degs, uncutStratumRank W C D v d ι ψ) ≤ ∑ _v : Fin m → Bool, B :=
      Finset.sum_le_sum fun v _ ↦ bound v
    _ = _ := by simp

end DimensionGrowth.BettiPhaseGraph
