/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjective
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeGenericDerived

/-! The precise open cover for arguments supported near the normalized
projective hyperplane: its open complement and all the nonleading spatial
coordinate charts cover the entire ambient projective scheme. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {n : ℕ} (u : Fin (n+1) → R)

/-- Pullback of an ambient nonleading spatial pivot is the corresponding
standard projective chart of the hyperplane. -/
theorem projectiveIncidence_preimagePivot (j : Fin (n+1)) :
    projectiveIncidence u ⁻¹ᵁ Proj.basicOpen (polyGrading R (n+1)) (X j.succ) =
      Proj.basicOpen (polyGrading R n) (X j) := by
  rw [projectiveIncidence, Proj.map_preimage_basicOpen]
  congr 1
  change aeval (R := R) (Fin.cons (linearIntercept u) X) (X j.succ) = X j
  simp

/-- All chartwise exchanges near the incidence can be glued using solely
nonleading spatial pivots. No point of the hyperplane is missed. -/
theorem projectiveIncidence_pivots_cover :
    (⨆ j : Fin (n+1), projectiveIncidence u ⁻¹ᵁ Proj.basicOpen (polyGrading R (n+1)) (X j.succ)) = ⊤ := by
  simp_rw [projectiveIncidence_preimagePivot]
  exact iSup_basicOpen_X_eq_top R n

/-- On the full ambient projective space, adjoining the open complement of
the normalized hyperplane to the same pivot charts covers every point. -/
theorem projectiveIncidence_openComplement_pivots_cover :
    incidenceComplement (projectiveIncidence u) ⊔
      (⨆ j : Fin (n+1), Proj.basicOpen (polyGrading R (n+1)) (X j.succ)) = ⊤ := by
  apply top_unique
  intro x _
  by_cases mem : x ∈ Set.range (projectiveIncidence u).base
  · obtain ⟨y,rfl⟩ := mem
    have hy : y ∈ (⨆ j : Fin (n+1), projectiveIncidence u ⁻¹ᵁ Proj.basicOpen (polyGrading R (n+1)) (X j.succ)) := by
      rw [projectiveIncidence_pivots_cover]; trivial
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact Or.inr (TopologicalSpace.Opens.mem_iSup.mpr ⟨j,hj⟩)
  · exact Or.inl mem

end DimensionGrowth.BettiIncidenceBaseChange
