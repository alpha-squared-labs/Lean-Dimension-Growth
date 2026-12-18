/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicCollapse
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest


def containedLine {k : Type} [Field k] {n : ℕ} (F : Poly k n) (S : Submodule k (Vec k n)) (y : Vec k n)
    := ∃ T : Submodule k (Vec k n), finrank k T = 2 ∧ T ≤ S ∧ y ∈ T ∧
    ∀ w ∈ T, eval w F = 0

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.quarticConicLine : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n} {a : Vec k n}
    {L : Vec k 3 →ₗ[k] Vec k n} {A : Poly k 3} {p q : Vec k 3},
    Centre F (L p) a → Function.Injective L → A.IsHomogeneous 2 → Irreducible A →
    eval p A = 0 → eval q A = 0 → A ∣ linearPullback L F → J F (L p) (L q) ≠ 0 →
    curved F (L p) ∧
      containedLine (imageFive F (L p) a) L.range (transPoint F (L p) a 1 (L q))

theorem Result.quarticConicLine : Claim.quarticConicLine := by
  intro k _ _ n F a L A p q c inj ha ia hp hq dvd nz
  obtain ⟨B,h⟩ := chooseResidual c inj ha ia hp dvd nz
  refine ⟨h.bendNonzero nz,(collapse L a p B).range,h.collapseRank,?_,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    exact L.range.add_mem ⟨w,rfl⟩ (L.range.smul_mem (shear L a p B w) ⟨p,rfl⟩)
  · rw [h.collapseValue hq]
    exact (collapse L a p B).range.smul_mem _ ⟨q,rfl⟩
  · rintro _ ⟨w,rfl⟩
    exact h.collapseAll nz w

end DimensionGrowth
