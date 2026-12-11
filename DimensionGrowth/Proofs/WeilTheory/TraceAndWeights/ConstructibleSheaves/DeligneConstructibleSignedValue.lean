/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneTensorDeckCoordinates

/-! The signed deck character in the fixed algebraic closure of ℚ₂. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

def stacksSignedValue (g : PhaseDeck k) : Coeff :=
  (if (phaseDeckCoordinates k g).2 then -1 else 1) * twoAdicLift ι ψ (phaseDeckCoordinates k g).1

theorem stacksSignedValue_complex (g : PhaseDeck k) : ι (stacksSignedValue ι ψ g) = arithmeticDeckCharacter ψ g := by
  rw [stacksSignedValue,arithmeticDeckCharacter_apply,phaseDeckCharacter,map_mul,twoAdicLift_apply]
  split <;> simp
end DimensionGrowth.Deligne
