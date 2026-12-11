/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantPreserverReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneTraceSection
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! A determinant isomorphism of the full ternary matrix space or of
trace sections with normal rank at least two preserves the rank-one
cone. Polarization gives a criterion in the coordinates of the
section, also for isomorphisms between two different sections. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Every cofactor vanishes precisely on matrices of rank at most one. -/
theorem determinantField_adjugateZero (M : Mat k 3) : M.adjugate=0 ↔ M.rank≤1 := by
  classical
  constructor
  · intro vanish
    obtain ⟨l,r,d,diag⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal M
    let U := (l.map TransvectionStruct.toMatrix).prod
    let V := (r.map TransvectionStruct.toMatrix).prod
    have left : IsUnit U.det := (TransvectionStruct.det_toMatrix_prod l) ▸ isUnit_one
    have right : IsUnit V.det := (TransvectionStruct.det_toMatrix_prod r) ▸ isUnit_one
    have changeFrame : U*M*V=diagonal d := diag
    have cof : (diagonal d).adjugate=0 := by
      rw [←changeFrame,adjugate_mul_distrib,adjugate_mul_distrib,vanish,zero_mul,mul_zero]
    let S := Finset.univ.filter fun i ↦ d i≠0
    have atMost : S.card≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      have ni : d i≠0 := (Finset.mem_filter.mp hi).2
      have nj : d j≠0 := (Finset.mem_filter.mp hj).2
      by_contra distinct
      have minor (a : Fin 3) := congrFun (congrFun cof a) a
      rw [adjugate_fin_three] at minor
      have m₀ := minor 0
      have m₁ := minor 1
      have m₂ := minor 2
      simp at m₀ m₁ m₂
      fin_cases i <;> fin_cases j <;> simp_all
    rw [←rank_mul_eq_right_of_isUnit_det U M left,
      ←rank_mul_eq_left_of_isUnit_det V (U*M) right,changeFrame,rank_diagonal]
    simpa [S,Fintype.card_subtype] using atMost
  · intro low
    obtain ⟨_,u,v,_,rfl⟩ := determinantRankOne_normalized M low
    ext i j
    rw [adjugate_fin_succ_eq_det_submatrix,det_fin_two]
    simp only [submatrix_apply,vecMulVec_apply,Matrix.zero_apply]
    ring

/-- Twice the differential of the determinant, recovered from four
values of its cubic polynomial. -/
theorem determinantField_tracePolarization (M D : Mat k 3) :
    2*(M.adjugate*D).trace=(M+D).det-(M-D).det-2*D.det := by
  simp [adjugate_fin_three,det_fin_three,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three]
  ring

/-- A trace section with normal of rank at least two has exactly the
rank-at-most-one matrices as its singular cone. A zero normal includes
the full determinant. Tangent tests use only the image of the frame. -/
theorem determinantField_rankOneTest {n : ℕ} (G : Vec k n →ₗ[k] Mat k 3) (N : Mat k 3)
    (image : Set.range G={M | (N*M).trace=0}) (normal : N=0 ∨ 2≤N.rank) (x : Vec k n) :
    (G x).rank≤1 ↔ (G x).det=0 ∧ ∀ y, ((G x).adjugate*G y).trace=0 := by
  let M := G x
  constructor
  · intro low
    have adj := (determinantField_adjugateZero M).mpr low
    refine ⟨?_,fun y ↦ by rw [show (G x).adjugate=0 from adj,zero_mul,trace_zero]⟩
    rw [det_eq_sum_mul_adjugate_row (G x) 0,show (G x).adjugate=0 from adj]
    simp
  · rintro ⟨singular,tests⟩
    have ann (D : Mat k 3) (inside : (N*D).trace=0) : (M.adjugate*D).trace=0 := by
      obtain ⟨y,rfl⟩ := (show D∈Set.range G from image.symm ▸ inside)
      exact tests y
    by_cases zero : N=0
    · exact (determinantField_adjugateZero M).mp (Matrix.ext_iff_trace_mul_right.mpr (fun D ↦ by
        simpa using ann D (by rw [zero,zero_mul,trace_zero])))
    obtain ⟨c,eq⟩ := determinantField_traceNormal N M.adjugate zero ann
    by_cases nc : c=0
    · exact (determinantField_adjugateZero M).mp (by simpa [nc] using eq)
    have rk : M.adjugate.rank=N.rank := by
      rw [eq,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nc)]
    have cap := Matrix.rank_mul_ge M M.adjugate
    rw [mul_adjugate,show M.det=0 from singular,zero_smul,rank_zero,Fintype.card_fin,rk] at cap
    exact (show M.rank≤1 by have := normal.resolve_left zero; omega)

/-- An isomorphism that preserves the determinant preserves the
rank-one incidence section in both directions. -/
theorem determinantField_preservesRankOne [NeZero (2:k)] {n : ℕ}
    (A B : Vec k n →ₗ[k] Mat k 3) (N P : Mat k 3)
    (ia : Set.range A={M | (N*M).trace=0}) (ib : Set.range B={M | (P*M).trace=0})
    (hn : N=0 ∨ 2≤N.rank) (hp : P=0 ∨ 2≤P.rank)
    (det : ∀ x,(A x).det=(B x).det) (x : Vec k n) : (A x).rank≤1 ↔ (B x).rank≤1 := by
  have tr (y : Vec k n) : ((A x).adjugate*A y).trace=((B x).adjugate*B y).trace := by
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    rw [determinantField_tracePolarization,determinantField_tracePolarization,←A.map_add,←A.map_sub,
      ←B.map_add,←B.map_sub,det,det,det]
  simp only [determinantField_rankOneTest A N ia hn,determinantField_rankOneTest B P ib hp,det,tr]

/-- The remaining projective geometry concerns the incidence section of
the rank-one Segre variety, with its actual linear embedding. -/
@[expose] def determinantIncidencePreservers (L : Type) [Field L] (r : ℕ) : Prop :=
  ∀ (n : ℕ) (A B : Vec L n →ₗ[L] Mat L 3) (N P : Mat L 3),
    N.rank=r → P.rank=r → Function.Injective A → Function.Injective B →
    Set.range A={M | (N*M).trace=0} → Set.range B={M | (P*M).trace=0} →
    (∀ x,(A x).rank≤1 ↔ (B x).rank≤1) →
    ∃ (twist : Bool) (U V : Mat L 3), IsUnit U ∧ IsUnit V ∧
      ∀ x,A x=U*(if twist then (B x)ᵀ else B x)*V

theorem determinantField_preserverOfIncidence (k : Type) [Field k] [Fintype k] (large : 3<ringChar k)
    {r : ℕ} (allowed : r=0 ∨ r=2 ∨ r=3) (classify : determinantIncidencePreservers (Alg k) r) :
    determinantFramePreservers (Alg k) r := by
  intro n A B N P hn hp ia ib ra rb det
  have char := Algebra.ringChar_eq k (Alg k)
  let : NeZero (2:Alg k) := ⟨fun zero ↦ (by omega : ¬ringChar (Alg k)≤2)
    (Nat.le_of_dvd (by decide) ((ringChar.spec (Alg k) 2).mp zero))⟩
  have normal (M : Mat (Alg k) 3) (rk : M.rank=r) : M=0 ∨ 2≤M.rank := by
    rcases allowed with h|h|h
    · apply Or.inl
      apply Matrix.mulVecLin_injective
      simpa using LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
        (M.finrank_range_mulVecLin.trans (rk.trans h)))
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  exact classify n A B N P hn hp ia ib ra rb
    (determinantField_preservesRankOne A B N P ra rb (normal N hn) (normal P hp) det)

theorem formsOfDeterminant_of_incidencePreservers
    (classify : ∀ (k : Type) [Field k] [Fintype k],3<ringChar k →
      ∀ r : ℕ,r=0 ∨ r=2 ∨ r=3 → determinantIncidencePreservers (Alg k) r) : Claim.formsOfDeterminant :=
  formsOfDeterminant_of_preservers 3 fun k _ _ large r allowed ↦
    determinantField_preserverOfIncidence k large allowed (classify k large r allowed)

end DimensionGrowth
