/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The restriction to the binary plane and the three ternary linear
coefficients bound the dimension of the transverse quadratic radical. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

/-- The coefficient columns span a space of dimension at most the rank of
the family of polynomials, over the ground field itself. -/
theorem quadricZeroCentre_binaryColumn_rank (Q : Fin N → Poly k 2) :
    finrank k (LinearMap.range (binaryMomentRows Q).mulVecLin) ≤
      finrank k (Submodule.span k (Set.range Q)) := by
  let U := Submodule.span k (Set.range Q)
  let _ : Module.Finite k U := Module.Finite.span_of_finite k (Set.finite_range Q)
  let c : Poly k 2 →ₗ[k] Vec k 3 := LinearMap.pi fun j ↦ lcoeff k (binaryMomentIndices j)
  have rows : U.map c=Submodule.span k (Set.range (binaryMomentRows Q).row) := by
    rw [Submodule.map_span,←Set.range_comp]
    rfl
  rw [Matrix.finrank_range_mulVecLin,←Matrix.finrank_span_range_row,←rows]
  exact Submodule.finrank_map_le ..

/-- Projecting the binary output columns to the cokernel of M retains
only the active radical outputs, giving N ≤ rank M + e_a + 3. -/
theorem quadricZeroCentre_radical_rank_bound [NeZero (2:k)]
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B) :
    let I := LinearMap.range M.mulVecLin
    let W := LinearMap.range (binaryMomentRows (quadricZeroCentreRestriction B)).mulVecLin
    N ≤ M.rank+finrank k (W.map I.mkQ)+3 := by
  intro I W
  let Q := quadricZeroCentreRestriction B
  have inside (z : Vec k 2) : (fun i ↦ eval z (Q i)) ∈ W := ⟨binaryMomentValue z,
    funext fun i ↦ (binaryMomentRows_eval Q (fun i ↦ homogeneous_linearPullback _ (hom i)) z i).symm⟩
  obtain ⟨L,split⟩ := quadricZeroCentre_ternaryOutput_split B hom
  have all := quadricZeroCentre_output_span M sym B essential W inside L split
  have projected : W.map I.mkQ ⊔ (LinearMap.range L).map I.mkQ=⊤ := by
    rw [←Submodule.map_sup,Submodule.map_mkQ_eq_top,←all]
    change I ⊔ (W ⊔ LinearMap.range L)=(W ⊔ I) ⊔ LinearMap.range L
    ac_rfl
  have size := Submodule.finrank_add_le_finrank_add_finrank (W.map I.mkQ) ((LinearMap.range L).map I.mkQ)
  rw [projected,finrank_top] at size
  have last : finrank k ((LinearMap.range L).map I.mkQ) ≤ 3 :=
    (Submodule.finrank_map_le ..).trans (L.finrank_range_le.trans_eq (finrank_fin_fun k))
  have dimensions := I.finrank_quotient_add_finrank
  rw [finrank_fin_fun,show finrank k I=M.rank from Matrix.finrank_range_mulVecLin _] at dimensions
  omega

/-- If the binary outputs span e dimensions, the independent radical
directions give N ≤ rank M + e + 3. -/
theorem quadricZeroCentre_effective_rank_bound [NeZero (2:k)]
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B) :
    N ≤ M.rank+finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))+3 := by
  have bound := quadricZeroCentre_radical_rank_bound M sym B hom essential
  exact bound.trans (Nat.add_le_add_right (Nat.add_le_add_left
    ((Submodule.finrank_map_le ..).trans (quadricZeroCentre_binaryColumn_rank _)) _) _)

/-- At binary rank zero every transverse rank below five is exhausted
by N=7 and R=4. At positive binary rank at most one, R=3 forces N=7. -/
theorem quadricZeroCentre_lowRank_alternatives [Fintype k] [NeZero (2:k)]
    (large : 7 ≤ N) (q : 3 < Fintype.card k) (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (full : effective F=N+3) (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3)
    (hom : ∀ i, (B i).IsHomogeneous 2) (C : Vec k 3 → k)
    (model : ∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) :
    let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
    (e=0 → 5 ≤ M.rank ∨ (N=7 ∧ M.rank=4)) ∧
    (e ≤ 1 → 4 ≤ M.rank ∨ (N=7 ∧ M.rank=3 ∧ e=1)) := by
  intro e
  have bound := quadricZeroCentre_effective_rank_bound M sym B hom
    (quadricZeroCentre_tangentEssential_of_effective q F cubic full M sym B C model)
  change N ≤ M.rank+e+3 at bound
  omega

end DimensionGrowth
