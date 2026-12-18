/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConeCut
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d r : ℕ}

def atPoint (F : Poly k 4) (x : Vec k 4) := {S : Set (Vec k 4) | Family F S ∧ x ∈ S}

structure Sparse (F P : Poly k 4) : Prop where
  cap : P.totalDegree ≤ pairCap
  exc : (familyCut F P).Finite
  count : (familyCut F P).ncard ≤ 4*pairCap
  through : ∀ x, eval x P ≠ 0 → (atPoint F x).Finite ∧ (atPoint F x).ncard ≤ 4*pairCap

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpConicFibres : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {F : Poly k 4},
    F.IsHomogeneous 4 → Irreducible F → conicWitness F ⊤ → ∃ P, Sparse F P

theorem Result.sharpConicFibres : Claim.sharpConicFibres := by
  intro k _ _ _ F hom irr witness
  obtain ⟨R,d,⟨x,_,y,_,on,zero,hit⟩,test⟩ := witness
  obtain ⟨P,dp,e⟩ := Deg.test d (Coords.self.append (Coords.fixed y))
  have cap : P.totalDegree ≤ pairCap := by simpa using dp
  obtain ⟨fin,b⟩ := familyCut_count hom irr on (show eval x P ≠ 0 by rwa [e])
  refine ⟨P,cap,fin,b.trans (Nat.mul_le_mul_left _ cap),?_⟩
  intro u nz
  rw [e] at nz
  obtain ⟨Q,dq,g⟩ := Deg.test d ((Coords.fixed u).append Coords.self)
  obtain ⟨finite,bound⟩ := familyCut_count hom irr zero (show eval y Q ≠ 0 by rwa [g])
  have sub : atPoint F u ⊆ familyCut F Q := by
    rintro S ⟨⟨⟨C,rfl⟩,inside⟩,hu⟩
    refine ⟨⟨⟨C,rfl⟩,inside⟩,?_⟩
    intro z hz
    rw [g]
    exact test u z (inside _ hu) (C.common inside hu hz)
  exact ⟨finite.subset sub,(Set.ncard_le_ncard sub finite).trans
    (bound.trans (Nat.mul_le_mul_left _ (by simpa using dq)))⟩

end DimensionGrowth
