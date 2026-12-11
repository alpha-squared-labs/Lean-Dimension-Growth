/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineRestrictedPencil

/-! Passing from the orthogonal hyperplane of a nonzero isotropic
direction to the ambient space adds two to the restricted rank. -/
public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem restrictedHyperplane_rankGain {k : Type} [Field k] {n : ℕ}
    (M : Mat k n) (sym : M.IsSymm) (W H : Submodule k (Vec k n)) (width : finrank k W+1=finrank k H)
    (b : Vec k n) (bw : b∈W) (orth : ∀ x,x∈W ↔ x∈H ∧ x ⬝ᵥ M *ᵥ b=0)
    (z : Vec k n) (hz : z∈H) (live : z ⬝ᵥ M *ᵥ b≠0) :
    finrank k W-finrank k (restrictedMatrixRadical M W)+2≤finrank k H-finrank k (restrictedMatrixRadical M H) := by
  have bh := ((orth b).mp bw).1
  have sub : restrictedMatrixRadical M H≤restrictedMatrixRadical M W := by
    intro x hx
    obtain ⟨xh,van⟩ := (mem_restrictedMatrixRadical ..).mp hx
    exact (mem_restrictedMatrixRadical ..).mpr ⟨(orth x).mpr ⟨xh,sym.dotProduct_mulVec_comm.trans (van b bh)⟩,
      fun v hv ↦ van v ((orth v).mp hv).1⟩
  have strict : restrictedMatrixRadical M H<restrictedMatrixRadical M W := lt_of_le_of_ne sub (by
    intro eq
    have mem : b∈restrictedMatrixRadical M W := (mem_restrictedMatrixRadical ..).mpr ⟨bw,fun v hv ↦ ((orth v).mp hv).2⟩
    exact live (((mem_restrictedMatrixRadical ..).mp (eq.symm ▸ mem)).2 z hz))
  have gain := Submodule.finrank_lt_finrank_of_lt strict
  have fit := Submodule.finrank_mono (inf_le_left : restrictedMatrixRadical M W≤W)
  change finrank k (restrictedMatrixRadical M W)≤finrank k W at fit
  omega

end DimensionGrowth
