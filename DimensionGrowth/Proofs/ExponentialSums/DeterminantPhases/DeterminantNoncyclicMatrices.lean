/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneImages
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A noncyclic ternary matrix over an algebraically closed field is
a scalar translate of the rank-one cone. The proof factors the
quadratic annihilator and applies the rank inequality for a zero product. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

theorem determinantNoncyclic_rankOneTranslate (J : Mat k 3)
    (noncyclic : ¬LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3)) :
    ∃ u : k, (J-u • (1 : Mat k 3)).rank≤1 := by
  classical
  obtain ⟨a,rel,i,nonzero⟩ := Fintype.not_linearIndependent_iff.mp noncyclic
  have annihil : a 0 • (1 : Mat k 3)+a 1 • J+a 2 • J^2=0 := by simpa [Fin.sum_univ_three] using rel
  by_cases low : a 2=0
  · have b : a 1≠0 := by
      intro zero
      have scalar : a 0 • (1 : Mat k 3)=0 := by simpa only [low,zero,zero_smul,add_zero] using annihil
      have c : a 0=0 := by simpa using congrFun (congrFun scalar 0) 0
      fin_cases i <;> contradiction
    have normalized := congrArg ((a 1)⁻¹ • ·) annihil
    simp only [smul_add,smul_smul,low,zero_smul,add_zero,inv_mul_cancel₀ b,one_smul,smul_zero] at normalized
    refine ⟨-((a 1)⁻¹*a 0),?_⟩
    rw [neg_smul,sub_neg_eq_add,add_comm,normalized,rank_zero]
    decide
  let b := (a 2)⁻¹*a 1
  let c := (a 2)⁻¹*a 0
  have normalized : c • (1 : Mat k 3)+b • J+J^2=0 := by
    simpa only [c,b,smul_add,smul_smul,inv_mul_cancel₀ low,one_smul,smul_zero] using
      congrArg ((a 2)⁻¹ • ·) annihil
  let p := Polynomial.C (1:k)*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c
  have deg : p.degree=2 := Polynomial.degree_quadratic one_ne_zero
  obtain ⟨u,root⟩ := IsAlgClosed.exists_root p (by rw [deg]; decide)
  have equation : u^2+b*u+c=0 := by simpa [p,Polynomial.IsRoot] using root
  let v := -b-u
  have sum : -(u+v)=b := by dsimp [v]; ring
  have product : u*v=c := by dsimp [v]; linear_combination -equation
  have factor : (J-u • (1 : Mat k 3))*(J-v • 1)=0 := by
    calc
      _ = J^2+(-(u+v)) • J+(u*v) • (1 : Mat k 3) := by
        simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,smul_smul,pow_two,
          neg_smul,add_smul]
        rw [mul_comm v u]
        abel
      _ = _ := by rw [sum,product,←normalized]; abel
  have ranks := Matrix.rank_add_rank_le_card_of_mul_eq_zero factor
  rw [Fintype.card_fin] at ranks
  by_cases small : (J-u • (1 : Mat k 3)).rank≤1
  · exact ⟨u,small⟩
  · exact ⟨v,by omega⟩

/-- The determinant of a scalar translate of any ternary rank-one
matrix depends on its trace alone. -/
theorem determinantRankOne_scalarShift {F : Type} [Field F] (R : Mat F 3) (low : R.rank≤1) (u : F) :
    (R+u • (1 : Mat F 3)).det=u^2*(u+R.trace) := by
  obtain ⟨_,x,y,_,rfl⟩ := determinantRankOne_normalized R low
  simp [Matrix.det_fin_three,Matrix.trace,Matrix.diag,vecMulVec,Fin.sum_univ_three]
  ring

/-- A traceless noncyclic ternary matrix of rank at least two has
nonzero determinant in characteristic different from two. -/
theorem determinantNoncyclic_traceless_invertible [NeZero (2:k)] (J : Mat k 3)
    (high : 2≤J.rank) (zero : J.trace=0) (noncyclic : ¬LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3)) :
    J.det≠0 := by
  obtain ⟨u,low⟩ := determinantNoncyclic_rankOneTranslate J noncyclic
  let R := J-u • (1 : Mat k 3)
  have unit : u≠0 := by
    rintro rfl
    simp only [zero_smul,sub_zero] at low
    omega
  have trace : R.trace= -(3*u) := by simp [R,trace_sub,trace_smul,zero,mul_comm]
  have original : R+u • (1 : Mat k 3)=J := sub_add_cancel .. 
  rw [←original,determinantRankOne_scalarShift R low u,trace,show u+ -(3*u)= -(2*u) by ring]
  exact mul_ne_zero (pow_ne_zero _ unit) (neg_ne_zero.mpr (mul_ne_zero (NeZero.ne _) unit))

end DimensionGrowth
