/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.DegreeDrop
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.SurfaceColumns
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.SurfaceDeficit

/-! The two estimates at the specified prime in the strong coefficient-height cutoff on the original integral
rows, before any choice of a nonzero maximal minor. -/

public noncomputable section
namespace DimensionGrowth

/-- The prescribed-prime estimates for a smooth residue class of an affine
cubic surface and for a plane curve with a drop in affine degree. -/
theorem localSmithGain : Claim.localSmithGain := by
  intro K _ _
  refine ⟨12, ?_⟩
  intro k _ _ red surj hchar t ht
  let P := RingHom.ker red
  let : P.IsPrime := RingHom.ker_isPrime red
  have hp : P ≠ ⊥ := residueKernel_ne_bot red (by omega)
  constructor
  · dsimp only
    intro g x hg hd hir hx
    let o : Fin (cubicPieceRank t) := ⟨0, Nat.succ_pos _⟩
    refine (monomialIdeal_of_precision P hp x t (4*(t/2)) (surfaceGeneratorCount t) ?_).trans
      (Ideal.pow_le_pow_right (surfaceJet_deficit t ht))
    intro d hd' j hj
    let w := surfaceWeight t (j+1)
    obtain ⟨hw, h₂⟩ := surfaceWeight_admissible (Nat.succ_le_of_lt hj)
    have he : 2*w+(j+1-2*w) = j+1 := Nat.add_sub_of_le h₂
    simpa only [he, surfaceGeneratorCount, P, w] using surfaceJet_columns red surj g x o hg hd hir hx (t := t) (by omega)
      (w := w) hw (j+1-2*w) d hd'
  · intro e b hb hbe he het
    dsimp only
    intro g x hg hG hz
    exact curveDrop_minorIdeal red surj hchar hb hbe he het g x hg hG hz

end DimensionGrowth
