/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGroundPencil

/-! The geometric displacement quotient uses essentiality of the same
normal block after extending the field of its coefficients. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- The matrix testing the radical consists of the tangential block and
the evaluations of the normal quadrics on the ground-field grid. Its
column rank is preserved over the algebraic closure. -/
theorem quadricZeroCentre_tangentEssential_geometric {k : Type} [Field k] [Fintype k] {N : ℕ}
    (M : Mat k N) (B : Fin N → Poly k 3) (ess : quadricZeroCentreTangentEssential M B) :
    quadricZeroCentreTangentEssential (M.map (algebraMap k (Alg k))) (fun i ↦ geometric (B i)) := by
  classical
  let K := Alg k
  let η := algebraMap k K
  let s := Fintype.card (Vec k 3)
  let e := Fintype.equivFin (Vec k 3)
  let H (j : Fin s) := quadricZeroCentreOutputs B (e.symm j)
  let T : Matrix (Fin (N+s)) (Fin N) k := Fin.append M H
  have topRow (i : Fin N) : T (i.castAdd s)=M i := Fin.append_left M H i
  have bottomRow (i : Fin s) : T (i.natAdd N)=H i := Fin.append_right M H i
  have injective : T.mulVecLin.ker=⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c h
    apply ess c
    · funext i
      have row := congrFun h (i.castAdd s)
      change T (i.castAdd s) ⬝ᵥ c=0 at row
      rwa [topRow] at row
    · intro p
      have row := congrFun h ((e p).natAdd N)
      change T ((e p).natAdd N) ⬝ᵥ c=0 at row
      rw [bottomRow,dotProduct_comm,show H (e p)=quadricZeroCentreOutputs B p from congrArg
        (quadricZeroCentreOutputs B) (e.symm_apply_apply p)] at row
      exact row
  have full : T.rank=N := by
    have h := T.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,injective,finrank_bot,add_zero,finrank_fin_fun] at h
    exact h
  let T' := T.map η
  have dim := T'.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,show T'.rank=T.rank from RegularRadical.matrixRank_map T η,full,finrank_fin_fun] at dim
  have trivial : T'.mulVecLin.ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro c radical van
  apply LinearMap.ker_eq_bot'.mp trivial
  funext i
  cases i using Fin.addCases with
  | left i =>
    change (fun j ↦ η (T (i.castAdd s) j)) ⬝ᵥ c = 0
    rw [topRow]
    exact congrFun radical i
  | right i =>
    let p := e.symm i
    have value (j : Fin N) : eval (extendVec η p) (geometric (B j))=η (eval p (B j)) :=
      (eval_map ..).trans (eval₂_comp η p _).symm
    change (fun j ↦ η (T (i.natAdd N) j)) ⬝ᵥ c = 0
    rw [bottomRow,dotProduct_comm]
    have h := van (extendVec η p)
    change c ⬝ᵥ (fun j ↦ eval (extendVec η p) (geometric (B j)))=0 at h
    simpa only [value,H,quadricZeroCentreOutputs,p] using h

end DimensionGrowth
