/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHessianPencil

/-! Rank gain for a pencil after restriction to the hyperplane. The
kernel and all three restricted radicals are computed in the original
space before passing to any chosen frame. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

theorem restrictedPencil_rankGain {k : Type} [Field k] [Infinite k] {n : ℕ}
    (M N : Mat k n) (sym : M.IsSymm) (S H : Submodule k (Vec k n)) (rad : restrictedMatrixRadical M H=S) :
    ∃ t : k, t≠0 ∧ finrank k H-finrank k S+(finrank k S-finrank k (restrictedMatrixRadical N S)) ≤
      finrank k H-finrank k (restrictedMatrixRadical (M+t • N) H) := by
  let b := finBasis k H
  let B : Matrix (Fin n) (Fin (finrank k H)) k := Matrix.of fun i j ↦ (b j).val i
  have cols : B.col=H.subtype ∘ b := rfl
  have inj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_iff.mpr
    (cols ▸ b.linearIndependent.map' H.subtype H.ker_subtype)
  have range : B.mulVecLin.range=H := by
    rw [B.range_mulVecLin,cols,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,H.range_subtype]
  let G (P : Mat k n) := Bᵀ*P*B
  have gram (P : Mat k n) : finrank k (restrictedMatrixRadical P H)+(G P).rank=finrank k H := by
    have d := flagFrame_gramRank B P inj
    rwa [range] at d
  have pair (P : Mat k n) (x y) : x ⬝ᵥ G P *ᵥ y=(B *ᵥ x) ⬝ᵥ P *ᵥ (B *ᵥ y) := by
    change x ⬝ᵥ (Bᵀ*P*B) *ᵥ y=_
    rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  have size (U : Submodule k (Vec k n)) (sub : U≤H) : finrank k (U.comap B.mulVecLin)=finrank k U := by
    have eq := (Submodule.equivMapOfInjective B.mulVecLin inj (U.comap B.mulVecLin)).finrank_eq
    rwa [Submodule.map_comap_eq_self (range.symm ▸ sub)] at eq
  have image (x : Vec k (finrank k H)) : B *ᵥ x∈H := range.le ⟨x,B.mulVecLin_apply x⟩
  let W := S.comap B.mulVecLin
  have sh : S≤H := rad ▸ inf_le_left
  have dead : W≤(G M).mulVecLin.ker := by
    intro x hx
    have h := ((mem_restrictedMatrixRadical M H _).mp (rad.symm ▸ (show B*ᵥx∈S from hx))).2
    apply dotProduct_eq_zero
    intro z
    exact (dotProduct_comm ..).trans ((pair M z x).trans (h _ (image z)))
  have radW : restrictedMatrixRadical (G N) W=(restrictedMatrixRadical N S).comap B.mulVecLin := by
    ext x
    change x∈restrictedMatrixRadical (G N) W ↔ B *ᵥ x∈restrictedMatrixRadical N S
    rw [mem_restrictedMatrixRadical,mem_restrictedMatrixRadical]
    apply and_congr_right fun _ ↦ ?_
    constructor
    · intro orth v hv
      obtain ⟨z,eq⟩ := (show v∈B.mulVecLin.range from range.symm ▸ sh hv)
      subst v
      exact (pair N z x).symm.trans (orth z hv)
    · exact fun orth z hz ↦ (pair N z x).trans (orth _ hz)
  have gs : (G M).IsSymm := by
    change (Bᵀ*M*B)ᵀ=Bᵀ*M*B
    simp [Matrix.transpose_mul,sym.eq,Matrix.mul_assoc]
  obtain ⟨t,nt,rk⟩ := symmetricPencil_rankGain (G M) (G N) gs W dead
  have lin : G (M+t • N)=G M+t • G N := by simp [G,Matrix.mul_add,Matrix.add_mul]
  have sw : finrank k W=finrank k S := size S sh
  have sr := size (restrictedMatrixRadical N S) (inf_le_left.trans sh)
  rw [radW,sw,sr,←lin] at rk
  have first := gram M
  rw [rad] at first
  have next := gram (M+t • N)
  exact ⟨t,nt,by omega⟩

end DimensionGrowth
