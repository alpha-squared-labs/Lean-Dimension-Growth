/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantNoncyclicMatrices
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! For a rank-two displacement the proportionality HAH ∈ kH cuts
out at least three independent frequency conditions. Along a trace
normal an entire such line forces HNH = 0 and rank(NH) = 1. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

set_option backward.isDefEq.respectTransparency false in
theorem determinantRankTwo_scalarFibre (H : Mat k 3) (rank : H.rank=2) :
    ∃ W : Submodule k (Mat k 3), finrank k W≤6 ∧ ∀ A : Mat k 3, (∃ c : k, H*A*H=c • H) → A∈W := by
  let V := Vec k 3
  let U := H.mulVecLin.range
  let q := H.mulVecLin.rangeRestrict
  let T : Mat k 3 →ₗ[k] Module.End k U := {
    toFun := fun A ↦ (q.comp A.mulVecLin).comp U.subtype
    map_add' := by
      intro A B
      apply LinearMap.ext
      intro x
      change q ((A+B) *ᵥ (x:V))=q (A *ᵥ (x:V))+q (B *ᵥ (x:V))
      rw [Matrix.add_mulVec,map_add]
    map_smul' := by
      intro c A
      apply LinearMap.ext
      intro x
      change q ((c • A) *ᵥ (x:V))=c • q (A *ᵥ (x:V))
      rw [Matrix.smul_mulVec,map_smul] }
  obtain ⟨I,right⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr H.mulVecLin.surjective_rangeRestrict)
  obtain ⟨P,left⟩ := U.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  have surj : Function.Surjective T := by
    intro f
    let M := I.comp (f.comp P)
    refine ⟨M.toMatrix',?_⟩
    apply LinearMap.ext
    intro x
    change q (M.toMatrix'.mulVecLin (x:V))=f x
    rw [LinearMap.mulVecLin_toMatrix']
    change q (I (f (P (x:V))))=f x
    rw [show P (x:V)=x from DFunLike.congr_fun left x]
    exact DFunLike.congr_fun right (f x)
  have dimU : finrank k U=2 := (finrank_range_mulVecLin H).trans rank
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=k) (V:=Mat k 3) (V₂:=Module.End k U) T
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_linearMap,dimU,Module.finrank_matrix] at dim
  have count : 4+finrank k T.ker=9 := by simpa using dim
  have ker : finrank k T.ker=5 := Nat.add_left_cancel (show 4+finrank k T.ker=4+5 from count)
  let S := k ∙ (LinearMap.id : Module.End k U)
  let W := S.comap T
  have bound := LinearMap.lift_rank_comap_le (R:=k) (M:=Mat k 3) (M':=Module.End k U) (f:=T) S
  simp only [←Submodule.finrank_eq_rank,Cardinal.lift_natCast] at bound
  have finite : finrank k W≤finrank k S+finrank k T.ker := by exact_mod_cast bound
  have scalar : finrank k S≤1 := by
    simpa [S] using finrank_span_le_ncard (R:=k) {(LinearMap.id : Module.End k U)} (Set.finite_singleton _)
  refine ⟨W,by omega,?_⟩
  rintro A ⟨c,eq⟩
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c,?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨y,hy⟩ := x.property
  apply Subtype.ext
  change c • (x:V)=H *ᵥ (A *ᵥ (x:V))
  rw [←hy]
  change c • (H *ᵥ y)=H *ᵥ (A *ᵥ (H *ᵥ y))
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,eq,Matrix.smul_mulVec]

theorem determinantRankTwo_singular (H : Mat k 3) (rank : H.rank=2) : H.det=0 := by
  by_contra regular
  have full := Matrix.rank_of_isUnit H ((Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr regular))
  rw [Fintype.card_fin,rank] at full
  contradiction

theorem determinantRankTwo_scalarDirection [IsAlgClosed k] [NeZero (2:k)] (H N : Mat k 3)
    (rank : H.rank=2) (high : 2≤N.rank) (trace : (N*H).trace=0) (scalar : ∃ c : k, H*N*H=c • H) :
    (N*H).rank=1 ∧ H*N*H=0 := by
  obtain ⟨c,eq⟩ := scalar
  let J := N*H
  have square : J^2=c • J := by
    change (N*H)^2=c • (N*H)
    rw [pow_two,show N*H*(N*H)=N*(H*N*H) by simp [Matrix.mul_assoc],eq,Matrix.mul_smul]
  have nc : ¬LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3) := by
    intro ind
    let a : Fin 3 → k := ![0,-c,1]
    have rel : ∑ i, a i • (![1,J,J^2] : Fin 3 → Mat k 3) i=0 := by simp [a,Fin.sum_univ_three,square]
    simpa [a] using Fintype.linearIndependent_iff.mp ind a rel 2
  have small : J.rank≤1 := by
    by_contra lower
    have inv := determinantNoncyclic_traceless_invertible J (by omega) trace nc
    exact inv (by simp [J,determinantRankTwo_singular H rank])
  have notzero : J≠0 := by
    intro van
    have dim := Matrix.rank_add_rank_le_card_of_mul_eq_zero (show N*H=0 from van)
    rw [Fintype.card_fin,rank] at dim
    omega
  have one : J.rank=1 := by
    by_contra ne
    exact notzero ((determinantFrame_rankLtOne J).mp (by omega))
  have c0 : c=0 := by
    by_contra different
    have bound := Matrix.rank_mul_le_right H J
    rw [show H*J=H*N*H from (Matrix.mul_assoc ..).symm,eq,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero different),rank,one] at bound
    omega
  exact ⟨one,eq.trans (by rw [c0,zero_smul])⟩

end DimensionGrowth
