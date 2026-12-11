/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianSmallCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Exact single transforms of ternary Hermitian matrices at every
nonzero frequency, including frequencies with a radical. -/

public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

theorem determinantHermitian_nonzeroSingleByRank (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (A : Mat E 3) (fixed : frobeniusAdj (k:=k) A=A) (nonzero : A≠0) (s t : ℂ) :
    let q : ℂ := Fintype.card k
    hermitianDetFourier ψ A s t=(s-t)*(if A.rank=1 then q^6-q^5+q^4-q^3
      else if A.rank=2 then q^4-q^3 else -q^3) := by
  intro q
  obtain ⟨P,a,pnz,eq,size⟩ := determinantHermitian_diagonalization deg A fixed
  obtain ⟨e,order⟩ := hermitianSupport_order a A.rank size
  let b := a ∘ e
  have pos : 0<A.rank := by
    by_contra! zero; exact nonzero ((determinantFrame_rankLtOne A).mp (by omega))
  have cap : A.rank≤3 := A.rank_le_width
  have first : b 0≠0 := (order 0).mpr pos
  rw [hermitianDetFourier_congruence deg ψ A P pnz,eq]
  change hermitianDetFourier ψ (hermitianDiagonalMatrix E a) s t=_
  rw [hermitianDetFourier_permute ψ a e]
  change hermitianDetFourier ψ (hermitianDiagonalMatrix E b) s t=_
  rw [hermitianDetFourier_head deg ψ nt b first]
  by_cases one : A.rank=1
  · have vanish : Fin.tail b=0 := by
      funext i
      by_contra nz
      have lt := (order i.succ).mp nz
      rw [one] at lt
      exact (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le i.val))) lt
    rw [ite_eq_left one,vanish,show hermitianDiagonalMatrix E (0:Vec k 2)=0 by simp [hermitianDiagonalMatrix,Function.comp_def],
      hermitianDetFourier_twoZero deg ψ]
    dsimp [q]; ring
  have second : Fin.tail b 0≠0 := (order (1:Fin 3)).mpr (by change 1<A.rank; omega)
  rw [ite_eq_right one,hermitianDetFourier_head deg ψ nt (Fin.tail b) second 0 1]
  by_cases two : A.rank=2
  · have vanish : Fin.tail (Fin.tail b)=0 := by
      funext i
      by_contra nz
      have lt := (order i.succ.succ).mp nz
      rw [two] at lt
      exact (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le i.val)))) lt
    rw [ite_eq_left two,vanish,show hermitianDiagonalMatrix E (0:Vec k 1)=0 by simp [hermitianDiagonalMatrix,Function.comp_def],
      hermitianDetFourier_oneZero ψ]
    dsimp [q]; ring
  have third : Fin.tail (Fin.tail b) 0≠0 := (order (2:Fin 3)).mpr (by change 2<A.rank; omega)
  rw [ite_eq_right two,hermitianDetFourier_head deg ψ nt _ third,hermitianDetFourier_empty]
  dsimp [q]; ring

end DimensionGrowth
