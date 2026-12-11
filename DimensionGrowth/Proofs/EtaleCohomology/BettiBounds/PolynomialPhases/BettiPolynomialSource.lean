/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialRepresentatives

/-! The remaining numerical Betti input can be stated entirely in terms of
compact modules of polynomial phases and polynomial units over the geometric
field. There are no unspecified étale operations in the source estimate. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier
namespace BettiPhaseGraph
variable {k : Type} [Field k] [Fintype k] {n b : ℕ}
local notation "Ω" => Alg k

theorem ranks_without_representatives (seed : EtaleData) (ι : Coeff →+* ℂ) (A : Phase k 0 n)
    (size : A.bounded b) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (i : ℕ)
    (pt : (A.domain 0).Nonempty)
    (missing : ¬ ∃ P Q, represents P (A.domain 0) (A.value 0) ∧ represents Q (A.domain 0) (A.unit 0)) :
    ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ 0 i =
      finrank Coeff (compactModule A size odd ι ψ i) := by
  classical
  have constant (one : ∀ x ∈ A.domain 0, A.unit 0 x = 1) : represents 1 (A.domain 0) (A.unit 0) :=
    fun x hx ↦ (map_one (eval x)).trans (one x hx).symm
  change geometricConstructiblePhaseRank _ _ _ _ _ _ = _
  unfold geometricConstructiblePhaseRank
  split
  · rename_i h
    obtain ⟨P,hP⟩ := polynomial_of_coordinateClass h.2.2.some.evaluation_eq
    exact (missing ⟨P,1,hP,constant h.2.1⟩).elim
  change geometricOpenPhaseRank _ _ _ _ _ _ = _
  rw [geometricOpenPhaseRank,ite_eq_left pt]
  split
  · rename_i h
    obtain ⟨P,hP⟩ := polynomial_of_coordinateClass h.2.some.evaluation_eq
    exact (missing ⟨P,1,hP,constant h.1⟩).elim
  unfold geometricKummerRank
  split
  · rename_i h
    obtain ⟨P,hP⟩ := polynomial_of_coordinateClass h.2.2.1.some.evaluation_eq
    obtain ⟨Q,hQ⟩ := polynomial_of_coordinateClass h.2.2.2.some.evaluation_eq
    exact (missing ⟨P,Q,hP,hQ⟩).elim
  change BettiPhaseGraph.rank seed ι (A.geometricFibre 0) ψ 0 i = _
  unfold BettiPhaseGraph.rank
  have h : ringChar k ≠ 2 ∧ ∃ c, ((A.geometricFibre 0).geometricFibre 0).bounded c :=
    ⟨odd,_,(A.geometricFibre 0).geometricFibre_bounded (A.geometricFibre_bounded size 0) 0⟩
  rw [dite_eq_left h]
  rfl

/-- Coordinate phases on the double graph have a single complexity bound
chosen before the field, phase and character. -/
theorem coordinatePhase_bounded (n b : ℕ) : ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    (A : Phase k 0 n), A.bounded b →
    (geometricPolynomialPhaseWithUnit (graph (A.domain 0) (A.value 0) (A.unit 0)) (coordinate 0)
      (fun x ↦ eval x (coordinate 1))).bounded B := by
  let c := n+2+b
  obtain ⟨B,bound⟩ := geometricPolynomialPhase_bounded (n+2) (c+c+c*c) 1
  refine ⟨B,?_⟩
  intro k _ _ A size
  let S := graph (A.domain 0) (A.value 0) (A.unit 0)
  have cx := complexity_nullary A size
  have first := bound k S (coordinate 0) cx (by simp [coordinate])
  have second := bound k S (coordinate 1) cx (by simp [coordinate])
  refine ⟨first.1,first.2.1,second.2.1,first.2.2.2.1,second.2.2.2.1,?_⟩
  intro x hx
  exact unit_nonzero A size (back x) hx

end BettiPhaseGraph

open BettiPhaseGraph

/-- Uniform sum for explicit compact modules on infinite geometric supports
with bounded polynomial phase graphs. No bound on the degree of a particular
off-support polynomial representative is imposed. -/
def PolynomialCompactBettiSum (ι : Coeff →+* ℂ) : Prop :=
  ∀ n b : ℕ, ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) n))
    (P Q : Poly (Alg k) n) (cx : ∃ c, complexity S c) (nz : ∀ x ∈ S, eval x Q ≠ 0)
    (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ), p₀ < ringChar k →
    (geometricPolynomialPhaseWithUnit S P (fun x ↦ eval x Q)).bounded b → ψ ≠ 1 → S.Infinite →
      (∑ i ∈ Finset.range (2*n+1), finrank Coeff (geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ i)) ≤ C

theorem uniformBetti_iff_polynomialCompactSum (seed : EtaleData) (ι : Coeff →+* ℂ) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) ↔ PolynomialCompactBettiSum ι := by
  apply (uniformBetti_iff_infiniteFibreSum seed ι).trans
  constructor
  · intro est n b
    obtain ⟨C,p,h⟩ := est n b
    refine ⟨C,p,?_⟩
    intro k _ _ S P Q cx nz odd ψ good size nt inf
    simpa only [geometricRanks_weightedPolynomial S P Q cx nz odd ι ψ] using
      h k (geometricPolynomialPhaseWithUnit S P (fun x ↦ eval x Q)) ψ good size nt inf
  · intro est n b
    obtain ⟨B,bound⟩ := coordinatePhase_bounded n b
    obtain ⟨C,p,h⟩ := est n b
    obtain ⟨D,q,g⟩ := est (n+2) B
    refine ⟨max C D,max 2 (max p q),?_⟩
    intro k _ _ A ψ good size nt inf
    have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left ..).trans_lt good)
    have large := (le_max_right ..).trans_lt good
    by_cases models : ∃ P Q, represents P (A.domain 0) (A.value 0) ∧ represents Q (A.domain 0) (A.unit 0)
    · obtain ⟨P,Q,val,unit⟩ := models
      have cx := Phase.nullaryDomain_constructible size
      have polynomialSize := bounded_representatives A size P Q val unit
      have nz (x) (hx : x ∈ A.domain 0) : eval x Q ≠ 0 := by
        have pair := section_mem (A.domain 0) (A.value 0) (A.unit 0) x hx
        have ne := unit_nonzero A size _ pair
        change eval _ (X _) ≠ 0 at ne
        rw [eval_X] at ne
        rw [unit x hx]
        change Fin.append x ![A.value 0 x,A.unit 0 x] ((1 : Fin 2).natAdd n) ≠ 0 at ne
        rwa [Fin.append_right] at ne
      simp_rw [ranks_of_representatives (seed.withBettiGraphRanks ι) ι A 0 P Q val unit cx nz odd ψ]
      exact (h k _ P Q cx nz odd ψ ((le_max_left ..).trans_lt large) polynomialSize nt inf).trans (le_max_left ..)
    · let S := graph (A.domain 0) (A.value 0) (A.unit 0)
      have infinite : S.Infinite := by
        intro finite
        apply inf
        apply (finite.image (front (n := 2))).subset
        intro x hx
        exact ⟨_,section_mem _ _ _ x hx,front_section _ _ x⟩
      have larger := g k S (coordinate 0) (coordinate 1) ⟨_,complexity_nullary A size⟩
        (unit_nonzero A size) odd ψ ((le_max_right ..).trans_lt large) (bound k A size) nt infinite
      simp_rw [ranks_without_representatives seed ι A size odd ψ _ inf.nonempty models]
      exact (Finset.sum_le_sum_of_subset (Finset.range_mono (show 2*n+1 ≤ 2*(n+2)+1 by omega))).trans
        (larger.trans (le_max_right ..))

end DimensionGrowth
