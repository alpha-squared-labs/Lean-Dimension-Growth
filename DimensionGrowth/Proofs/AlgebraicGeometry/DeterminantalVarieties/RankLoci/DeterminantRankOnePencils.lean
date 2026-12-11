/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneImages

/-! A pencil of rank-one matrices has a fixed column line or a
fixed row line. It suffices to test the constant term and its
sum with the specified nonzero rank-one direction. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem vectorMinor_of_not_multiple (x u : Vec k 3) (nz : u≠0) (ind : ¬∃ c : k, x=c • u) :
    ∃ i j : Fin 3, x i*u j-x j*u i≠0 := by
  by_contra! vanish
  obtain ⟨a,ua⟩ := Function.ne_iff.mp nz
  change u a≠0 at ua
  apply ind
  refine ⟨x a/u a,funext fun j ↦ ?_⟩
  change x j=x a/u a*u j
  field_simp
  exact sub_eq_zero.mp (vanish j a)

theorem determinantRankOne_pencil (A : Mat k 3) (u v : Vec k 3) (nu : u≠0) (nv : v≠0)
    (low : A.rank≤1) (pencil : (A+vecMulVec u v).rank≤1) :
    (∃ y : Vec k 3, A=vecMulVec u y) ∨ (∃ x : Vec k 3, A=vecMulVec x v) := by
  obtain ⟨_,x,y,_,eq⟩ := determinantRankOne_normalized A low
  by_cases col : ∃ c : k,x=c • u
  · obtain ⟨c,cx⟩ := col
    refine Or.inl ⟨c • y,?_⟩
    rw [eq,cx]
    ext a b
    simp [vecMulVec,mul_left_comm,mul_assoc]
  by_cases row : ∃ c : k,y=c • v
  · obtain ⟨c,cy⟩ := row
    refine Or.inr ⟨c • x,?_⟩
    rw [eq,cy]
    ext a b
    simp [vecMulVec,mul_left_comm,mul_assoc]
  obtain ⟨i,j,m₁⟩ := vectorMinor_of_not_multiple x u nu col
  obtain ⟨a,b,m₂⟩ := vectorMinor_of_not_multiple y v nv row
  obtain ⟨_,p,q,_,sum⟩ := determinantRankOne_normalized _ pencil
  let M := A+vecMulVec u v
  have minor : M i a*M j b-M i b*M j a=0 := by
    rw [show M=vecMulVec p q from sum]
    simp only [vecMulVec_apply]
    ring
  have factor : (x i*u j-x j*u i)*(y a*v b-y b*v a)=0 := by
    calc
      _ = M i a*M j b-M i b*M j a := by
        simp only [M,eq,Matrix.add_apply,vecMulVec_apply]
        ring
      _ = 0 := minor
  exact (mul_ne_zero m₁ m₂ factor).elim

end DimensionGrowth
