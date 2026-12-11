/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierStratumRankCodimension
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! The ordinary support clause of FOURIER on an arbitrary constructible
geometric domain with trivial quadratic weight. -/
public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier

/-- A frequency-independent finite sum of ranks preserves a common
codimension bound for their nonvanishing loci. -/
theorem codimAtLeast_of_rankSum {K J : Type} [Field K] [Fintype J] {m c : ℕ}
    (rank : Vec K m → ℕ) (part : J → Vec K m → ℕ) (bound : ∀ w, rank w ≤ ∑ j, part j w)
    (supports : ∀ j, codimAtLeast {w | part j w ≠ 0} c) : codimAtLeast {w | rank w ≠ 0} c := by
  classical
  let U (s : Finset J) : Set (Vec K m) := ⋃ j ∈ s, {w | part j w ≠ 0}
  have dim (s : Finset J) : codimAtLeast (U s) c := by
    induction s using Finset.induction_on with
    | empty => exact Or.inl (by simp [U])
    | @insert j s _ ih =>
      simpa only [U,Finset.set_biUnion_insert] using codimAtLeast_union (supports j) ih
  have incl : {w | rank w ≠ 0} ⊆ U Finset.univ := by
    intro w hw
    by_contra out
    have zero (j : J) : part j w = 0 := by
      by_contra h
      exact out (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,h⟩⟩)
    exact hw (Nat.eq_zero_of_le_zero (by simpa only [zero,Finset.sum_const_zero] using bound w))
  rcases dim Finset.univ with empty | ⟨le,cap⟩
  · rw [empty] at incl
    exact Or.inl (Set.eq_empty_of_subset_empty incl)
  · exact Or.inr ⟨le,(affineDim_mono incl).trans cap⟩

end DimensionGrowth.Fourier
namespace DimensionGrowth.Twists
open DimensionGrowth.Fourier BettiPhaseGraph EllipticArtinSchreier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ} (T : Twists k p n m)
    (size : T.size b) (z : Vec (Alg k) p)
local notation "Ω" => Alg k
local notation "dom" => T.domain z
local notation "Q" => fourierComponentRing (dom)
local notation "V" => Spec (.of (Q))

include size in
/-- On the shared geometric realization, finite output fibres give the codimension bound in every
degree for a bounded constructible fibre with unit weight. -/
theorem constructibleDomain_rankCodimension (base : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (fib : T.finiteFibres)
    (unit : ∀ y ∈ dom, eval (Fin.append z y) (geometric T.unit) = 1)
    (e d : ℕ) (dim : affineDim (dom) = e) :
    codimAtLeast {w | (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) d ≠ 0} (d-e) := by
  by_cases low : d ≤ e
  · rw [Nat.sub_eq_zero_of_le low]
    exact Or.inr ⟨Nat.zero_le _,by simpa using (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)⟩
  have pt : (dom).Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dim
    exact WithBot.bot_ne_coe dim
  let P := fun w ↦ T.constructiblePhaseModel size z w pt
  let := Deligne.phaseCoordinateRing_nontrivial (P 0)
  let := Deligne.geometricTwo_neZero odd
  let := ((algebraMap Ω (Q)).comp (algebraMap k Ω)).toAlgebra
  let C := fun w ↦ (fourierAmbientCoverModel (k := k) (K := Ω) (P w).phase).base
  obtain ⟨t,zs,_,_,_,rule,sum⟩ := T.uniformStratumRankSum size z pt base odd unit
  let W := polynomialTestOpens (dom) (𝟙 (V)) t
  let part := fun (v : Fin t.card → Bool) (w : Vec Ω m) ↦
    if polynomialVanishingProfile t v ∈ zs then uncutStratumRank W (C w)
      (fourierIntegralLevelDiagram (k := k) (P w).phase) v d ι ψ else 0
  apply codimAtLeast_of_rankSum _ part (fun w ↦ sum w d ι ψ)
  intro v
  by_cases ok : polynomialVanishingProfile t v ∈ zs
  · simpa only [part,ite_eq_left ok] using T.stratumRankCodimension size z pt ι ψ odd nt fib t v
      (fun y h ↦ (rule y).mpr (h.symm ▸ ok)) e d dim (by omega)
  · exact Or.inl (by simp [part,ok])

end DimensionGrowth.Twists
