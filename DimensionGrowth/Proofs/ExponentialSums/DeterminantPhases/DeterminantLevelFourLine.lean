/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantLevelFourMask
import DimensionGrowth.Proofs.Algebra.Polynomials.PowerSubstitution

/-! A geometric nonzero value of the level-four polynomial gives a
uniform bound for the number of exceptional parameters over the
original finite field, including the quadratic-extension presentation. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem determinantCoset_levelFourLine :
    ∃ D, ∀ (k E L : Type) [Field k] [Fintype k] [Field E] [Field L] [Algebra k E] [Algebra k L]
      [NeZero (3:E)] (φ : E →ₐ[k] L) (H A N : Mat E 3),
      (∃ s : L, determinantLevelFourMask (H.map φ) (A.map φ+s • N.map φ)≠0) →
      (Finset.univ.filter (fun t : k ↦ detExceptional 4 H (A+t • N))).card≤D := by
  obtain ⟨D,bound⟩ := determinantLevelFourMask_degree
  refine ⟨D,?_⟩
  intro k E L _ _ _ _ _ _ _ φ H A N witness
  let ι := (C : L →+* Poly L 1)
  let G := (H.map φ).map ι
  let B := (A.map φ).map ι+(X (0 : Fin 1) : Poly L 1) • (N.map φ).map ι
  let P := determinantLevelFourMask G B
  have degree : P.totalDegree≤D := by
    apply bound L 1 G B
    · intro i j
      simp [G,ι,Matrix.map_apply]
    · intro i j
      change (C (φ (A i j)) + X (0 : Fin 1)*C (φ (N i j)) : Poly L 1).totalDegree≤1
      apply (totalDegree_add ..).trans (max_le (by simp) ?_)
      exact (totalDegree_mul ..).trans (by simp)
  let q := powerSubstitution 1 P
  have small : q.natDegree≤D :=
    (show q.natDegree≤P.totalDegree from by simpa using powerSubstitution_degree (by decide : 1≤1) P).trans degree
  have val (s : L) : q.eval s=determinantLevelFourMask (H.map φ) (A.map φ+s • N.map φ) := by
    change (powerSubstitution 1 P).eval s=_
    rw [powerSubstitution_eval,show (fun i : Fin 1 ↦ s^(1:ℕ)^i.val)=(fun _ ↦ s) by simp,
      show P=determinantLevelFourMask G B from rfl,determinantLevelFourMask_map]
    congr 1
    · ext i j
      simp [G,ι,Matrix.map_apply]
    · ext i j
      change eval (fun _ : Fin 1 ↦ s) (C (φ (A i j))+X (0 : Fin 1)*C (φ (N i j)))=_
      simp [Matrix.map_apply]
  obtain ⟨s,good⟩ := witness
  have nz : q≠0 := fun zero ↦ good ((val s).symm.trans (by simp [zero]))
  have roots := (Multiset.toFinset_card_le q.roots).trans (q.card_roots'.trans small)
  apply le_trans _ roots
  apply Finset.card_le_card_of_injOn (algebraMap k L) _ (algebraMap k L).injective.injOn
  intro t mem
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots nz).mpr
  change q.eval (algebraMap k L t)=0
  rw [val]
  have van := determinantLevelFourMask_of_exceptional _ _ (Finset.mem_filter.mp mem).2
  have compatible : (A+t • N).map φ=A.map φ+algebraMap k L t • N.map φ := by
    ext i j
    change φ (A i j+t • N i j)=φ (A i j)+algebraMap k L t*φ (N i j)
    simp [Algebra.smul_def]
  rw [←compatible]
  exact (determinantLevelFourMask_map φ.toRingHom H (A+t • N)).symm.trans ((congrArg φ van).trans φ.map_zero)

end DimensionGrowth
