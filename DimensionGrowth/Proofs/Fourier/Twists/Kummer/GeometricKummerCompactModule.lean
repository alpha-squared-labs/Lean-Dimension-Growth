/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerUnitChart
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport

/-! Compact cohomology on the intrinsic unit chart of a constructible
geometric fibre. Tensor with the sign line before imposing the mask on
the original integral coefficient tower. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth
open KummerSign ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
variable {S : Set (Vec (Alg k) n)} {v u : Vec (Alg k) n → Alg k}
namespace ConstructiblePhaseModel
variable (P : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
  (nonzero : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)
local notation "Q" => fourierComponentRing S
local notation "A₀" => U.unitChart
local notation "loc" => algebraMap (Q) (A₀)
local notation "Λ" => Integral k

/-- One additive functor uses the same compactification and mask in all
frequencies, degrees and specializations for this fixed unit and locus. -/
def unitCompactFunctor : AffineModules (A₀) (Λ) ⥤ ModuleCat.{0} Coeff :=
  letI := U.unitChart_nontrivial nonzero
  letI := ((algebraMap (Alg k) (A₀)).comp (algebraMap k (Alg k))).toAlgebra
  compactAdicFunctor (loc P.phase) (U.unitCompactification odd).j U.unitChartCut i ι ψ

local notation "H" => P.unitCompactFunctor U nonzero odd ι ψ i
local notation "et" => U.unitChartEtale odd nonzero

/-- Specialized two-adic compact module of the actual weighted fibre. -/
def signCompactModule := (H).obj (signSheaf (loc U.phase) (et) (Λ))

def permutationCompactModule := (H).obj (permutationSheaf (loc U.phase) (et) (Λ))

def signCompactRetract : Retract (P.signCompactModule U nonzero odd ι ψ i) (P.permutationCompactModule U nonzero odd ι ψ i) :=
  letI := U.unitChart_nontrivial nonzero
  letI := ((algebraMap (Alg k) (A₀)).comp (algebraMap k (Alg k))).toAlgebra
  adicSignRetract (loc P.phase) (U.unitCompactification odd).j (loc U.phase) (et) U.unitChartCut i ι ψ

theorem signCompact_finrank_le [Module.Finite Coeff (P.permutationCompactModule U nonzero odd ι ψ i)] :
    finrank Coeff (P.signCompactModule U nonzero odd ι ψ i) ≤ finrank Coeff (P.permutationCompactModule U nonzero odd ι ψ i) :=
  let t := P.signCompactRetract U nonzero odd ι ψ i
  LinearMap.finrank_le_finrank_of_injective ((ModuleCat.mono_iff_injective t.i).mp inferInstance)

end ConstructiblePhaseModel

/-- On every bounded nontrivially weighted polynomial fibre the rank is
fixed by its actual compact module; the input value covers the other cases. -/
def geometricKummerRank (S : Set (Vec (Alg k) n)) (v u : Vec (Alg k) n → Alg k)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i fallback : ℕ) : ℕ := by
  classical
  exact if h : (ringChar k ≠ 2 ∧ (∀ x ∈ S, u x ≠ 0)) ∧ (¬ ∀ x ∈ S, u x = 1) ∧
      Nonempty (ConstructiblePhaseModel (k := k) S v) ∧ Nonempty (ConstructiblePhaseModel (k := k) S u) then
    finrank Coeff (h.2.2.1.some.signCompactModule h.2.2.2.some h.1.2 h.1.1 ι ψ i)
  else fallback

theorem geometricKummerRank_eq (P : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
    (nonzero : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2) (nontrivial : ¬ ∀ x ∈ S, u x = 1)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i fallback : ℕ) :
    geometricKummerRank S v u ι ψ i fallback = finrank Coeff (P.signCompactModule U nonzero odd ι ψ i) := by
  classical
  have h := And.intro (And.intro odd nonzero) (And.intro nontrivial (And.intro (Nonempty.intro P) (Nonempty.intro U)))
  simp only [geometricKummerRank,dite_eq_left h]
  rw [Subsingleton.elim h.2.2.1.some P,Subsingleton.elim h.2.2.2.some U]

end DimensionGrowth
