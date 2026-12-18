/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LineTest
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest


end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticPairTest : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n},
    8 ≤ n → geoForm 4 F → (∀ v ∈ vertex F, v = 0) →
    ∃ V : Set (Vec (Alg K) (4*n)), complexity V (frameBudget n) ∧
      dimAtMost V ((4*n-1:ℕ):ℤ) ∧ ∀ z : Fin 4 → Vec K n, geometricFrame z ∉ V →
        ∀ b : Basis (Fin 4) K (Submodule.span K (Set.range z)),
          conicWitness (geometric (linearPullback (frameEmbedding b) F)) ⊤

theorem Result.quarticPairTest : Claim.quarticPairTest := by
  intro K _ _ n F size geo full
  obtain ⟨R,dr,nz,test⟩ := quarticConicWitness size (geo.1.map _) geo.2 (geometricFull full)
  have b : 4*n ≤ frameBudget n := by unfold frameBudget;omega
  have e := exceptionSet (by omega : 1 ≤ 4*n) b (dr.trans (by unfold frameBudget;omega)) nz
  refine ⟨_,e.1,e.2,?_⟩
  intro z miss B
  have witness := test (geometricFrame z) miss
  have ran : (liftedFrame B).range = baseSpace (Submodule.span K (Set.range z)) :=
    (frameEmbedding_baseChange B).2
  rw [frameSpace,←ran] at witness
  rw [liftPull]
  exact witness.pull (frameEmbedding_baseChange B).1

end DimensionGrowth
