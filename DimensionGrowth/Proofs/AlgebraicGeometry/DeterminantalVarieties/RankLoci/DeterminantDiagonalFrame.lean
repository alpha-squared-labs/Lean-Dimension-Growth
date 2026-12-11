/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantRulingFrames
import Mathlib.Data.Matrix.Basis

/-! Three rank-one matrices with invertible sum are simultaneous
matrix units in independent row and column frames. An additional
rank-one matrix adjacent to two distinct diagonal units lies on one
of the two opposite off-diagonal lines. -/

@[expose] public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

def determinantUnit (k : Type) [Field k] (i j : Fin 3) : Mat k 3 := Matrix.single i j 1

theorem determinantField_unitTensor (i j : Fin 3) :
    determinantUnit k i j=vecMulVec (Pi.single i 1) (Pi.single j 1) :=
  Matrix.single_eq_single_vecMulVec_single i j

theorem determinantField_unitFrame (U V : Mat k 3) (i j : Fin 3) :
    U*determinantUnit k i j*V=vecMulVec (U.col i) (V.row j) := by
  rw [determinantField_unitTensor,mul_vecMulVec,vecMulVec_mul]
  simp [Matrix.col,Matrix.row]

theorem determinantField_normalizeDiagonal (T : Mat k 3 →ₗ[k] Mat k 3)
    (low : ∀ i,(T (determinantUnit k i i)).rank≤1) (invertible : (T 1).det≠0) :
    ∃ (U V : Mat k 3) (S : Mat k 3 →ₗ[k] Mat k 3),IsUnit U ∧ IsUnit V ∧
      (∀ M,T M=U*S M*V) ∧ ∀ i,S (determinantUnit k i i)=determinantUnit k i i := by
  choose _ u v _ vals using fun i ↦ determinantRankOne_normalized (T (determinantUnit k i i)) (low i)
  let U : Mat k 3 := Matrix.of fun i j ↦ u j i
  let V : Mat k 3 := Matrix.of v
  have frame (i) : T (determinantUnit k i i)=U*determinantUnit k i i*V :=
    (vals i).trans (determinantField_unitFrame U V i i).symm
  have units : ∑ i,determinantUnit k i i=1 := Matrix.sum_single_one
  have sum : T 1=U*V := by
    calc
      _ = ∑ i,T (determinantUnit k i i) := by rw [←map_sum,units]
      _ = U*(∑ i,determinantUnit k i i)*V := by simp only [frame,Finset.mul_sum,Finset.sum_mul]
      _ = _ := by rw [units,mul_one]
  rw [sum,det_mul] at invertible
  have hu := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul invertible)
  have hv := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul invertible)
  let S := (LinearMap.mulRight k V⁻¹).comp ((LinearMap.mulLeft k U⁻¹).comp T)
  have recover (M) : U*S M*V=T M := by
    change U*(U⁻¹*T M*V⁻¹)*V=T M
    rw [←Matrix.mul_assoc U,←Matrix.mul_assoc U,mul_nonsing_inv U hu,one_mul,Matrix.mul_assoc,
      nonsing_inv_mul V hv,mul_one]
  refine ⟨U,V,S,(Matrix.isUnit_iff_isUnit_det U).mpr hu,(Matrix.isUnit_iff_isUnit_det V).mpr hv,
    fun M ↦ (recover M).symm,?_⟩
  intro i
  change U⁻¹*T (determinantUnit k i i)*V⁻¹=_
  rw [frame,←Matrix.mul_assoc U⁻¹,←Matrix.mul_assoc U⁻¹,nonsing_inv_mul U hu,one_mul,Matrix.mul_assoc,
    mul_nonsing_inv V hv,mul_one]

/-- The other two corners of a square are the only common neighbors
of two distinct diagonal units in the projective rank-one locus. -/
theorem determinantField_crossedUnits (i j : Fin 3) (different : i≠j) (X : Mat k 3) (low : X.rank≤1)
    (first : (X+determinantUnit k i i).rank≤1) (second : (X+determinantUnit k j j).rank≤1) :
    (∃ c : k,X=c • determinantUnit k i j) ∨ (∃ c : k,X=c • determinantUnit k j i) := by
  by_cases zero : X=0
  · exact Or.inl ⟨0,zero.trans (zero_smul ..).symm⟩
  let e (s : Fin 3) : Vec k 3 := Pi.single s 1
  have ne (s) : e s≠0 := fun z ↦ (one_ne_zero : (1:k)≠0) (by simpa [e] using congrFun z s)
  have independent (c : k) : e i≠c • e j := by
    intro eq
    exact (one_ne_zero : (1:k)≠0) (by simpa [e,Pi.single_apply,different] using congrFun eq i)
  rw [determinantField_unitTensor] at first second
  rcases determinantRankOne_pencil X (e i) (e i) (ne i) (ne i) low first with ci|ri <;>
    rcases determinantRankOne_pencil X (e j) (e j) (ne j) (ne j) low second with cj|rj
  · obtain ⟨a,ea⟩ := ci
    obtain ⟨b,eb⟩ := cj
    have na : a≠0 := by rintro rfl; exact zero (ea.trans (vecMulVec_zero _))
    obtain ⟨c,wrong⟩ := determinantField_tensorColumn na (ea.symm.trans eb)
    exact (independent c wrong).elim
  · rw [determinantField_unitTensor]
    exact Or.inl (determinantField_tensorCrossing (ne i) ci rj)
  · right
    rw [determinantField_unitTensor]
    exact determinantField_tensorCrossing (ne j) cj ri
  · obtain ⟨a,ea⟩ := ri
    obtain ⟨b,eb⟩ := rj
    have na : a≠0 := by rintro rfl; exact zero (ea.trans (zero_vecMulVec _))
    obtain ⟨c,wrong⟩ := determinantField_tensorRow na (ea.symm.trans eb)
    exact (independent c wrong).elim

end DimensionGrowth
