/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphAmplitude

/-! A coefficient module for each branch of the prescribed rank of a
bounded phase. The module is specified before selecting an étale signature. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n) (size : A.bounded b)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (z : Vec (Alg k) p) (i : ℕ)

/-- For bounded odd-characteristic fibres this always chooses an actual
compact module, including the joint graph for locally presented functions. -/
def originalPhaseCompactModule : ModuleCat.{0} Coeff := by
  classical
  let S := A.domain z
  let P := ConstructiblePhaseModel (k := k) S (A.value z)
  let U := ConstructiblePhaseModel (k := k) S (A.unit z)
  let one := ∀ x ∈ S, A.unit z x = 1
  if h : (ringChar k ≠ 2 ∧ 1 < affineDim S) ∧ one ∧ Nonempty P then
    exact h.2.2.some.compactModule odd ι ψ i
  else if S.Nonempty then
    if h : one ∧ Nonempty (OpenPhaseModel S (A.value z)) then
      exact h.2.some.compactModule ι ψ i
    else if h : (ringChar k ≠ 2 ∧ ∀ x ∈ S, A.unit z x ≠ 0) ∧ ¬ one ∧ Nonempty P ∧ Nonempty U then
      exact h.2.2.1.some.signCompactModule h.2.2.2.some h.1.2 odd ι ψ i
    else
      exact BettiPhaseGraph.compactModule (A.geometricFibre z) (A.geometricFibre_bounded size z) odd ι ψ i
  else exact ModuleCat.of Coeff PUnit

/-- The branch choices give exactly the rank of every shared graph
realization, even on an empty fibre or a graph without global representatives. -/
theorem originalPhaseCompactModule_finrank (seed : EtaleData) :
    Module.finrank Coeff (originalPhaseCompactModule A size odd ι ψ z i) =
      ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ z i := by
  classical
  change _ = geometricConstructiblePhaseRank _ _ _ _ _ _
  unfold geometricConstructiblePhaseRank originalPhaseCompactModule
  dsimp only
  split
  · rename_i h
    rw [dite_eq_left h]
  · rename_i h
    rw [dite_eq_right h]
    change _ = geometricOpenPhaseRank _ _ _ _ _ _
    unfold geometricOpenPhaseRank
    split
    · rename_i inside
      rw [dite_eq_left inside]
      split
      · rename_i hi
        rw [dite_eq_left hi]
      · rename_i hi
        rw [dite_eq_right hi]
        unfold geometricKummerRank
        split
        · rename_i hu
          rw [dite_eq_left hu]
        · rename_i hu
          rw [dite_eq_right hu]
          change _ = BettiPhaseGraph.rank seed ι (A.geometricFibre z) ψ 0 i
          unfold BettiPhaseGraph.rank
          rw [dite_eq_left (show ringChar k ≠ 2 ∧ ∃ c, ((A.geometricFibre z).geometricFibre 0).bounded c from
            ⟨odd, _, A.geometricFibre_bounded size z⟩)]
          rfl
    · rename_i outside
      rw [dite_eq_right outside]
      exact Module.finrank_zero_of_subsingleton

end DimensionGrowth.Fourier
