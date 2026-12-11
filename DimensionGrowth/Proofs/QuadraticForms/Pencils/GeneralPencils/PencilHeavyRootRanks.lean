/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHessianPencil
import Mathlib.Algebra.MvPolynomial.Funext

/-! The first nonzero determinant coefficient at a rank drop.
If the root order exceeds the corank, the complementary member is
degenerate on the kernel of this member. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def affinePencilDet (M N : Mat k n) : Poly k 1 :=
  (M.map (C : k →+* Poly k 1)+(X (0:Fin 1) : Poly k 1) • N.map (C : k →+* Poly k 1)).det

theorem affinePencilDet_eval (M N : Mat k n) (s : Vec k 1) :
    eval s (affinePencilDet M N)=(M+s 0 • N).det := by
  rw [affinePencilDet,RingHom.map_det,RingHom.mapMatrix_apply]
  congr 1
  ext i j
  simp [Matrix.map_apply]

/-- If the first q coefficients vanish for q larger than the corank
of the constant symmetric member, its kernel has a nonzero vector
orthogonal to the kernel for the second member. -/
theorem symmetricPencil_heavyRoot_kernel [Infinite k] (M N : Mat k n) (sym : M.IsSymm)
    {q : ℕ} (heavy : (X (0:Fin 1))^q ∣ affinePencilDet M N) (mult : finrank k M.mulVecLin.ker<q) :
    0<finrank k (restrictedMatrixRadical N M.mulVecLin.ker) := by
  classical
  by_contra! small
  let W := M.mulVecLin.ker
  let e := finrank k W
  let b := finBasis k W
  let B : Matrix (Fin n) (Fin e) k := Matrix.of fun i j ↦ (b j).val i
  have cols : B.col=W.subtype ∘ b := rfl
  have inj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_iff.mpr
    (cols ▸ b.linearIndependent.map' W.subtype W.ker_subtype)
  have range : B.mulVecLin.range=W := by
    rw [B.range_mulVecLin,cols,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,W.range_subtype]
  have gram := flagFrame_gramRank B N inj
  rw [range] at gram
  let G := Bᵀ*N*B
  have full : G.rank=e := by
    change finrank k (restrictedMatrixRadical N W)+G.rank=e at gram
    change finrank k (restrictedMatrixRadical N W)≤0 at small
    omega
  have sur : Function.Surjective G.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using full)
  have nonzero : G.det≠0 := (Matrix.mulVec_surjective_iff_isUnit.mp sur).map Matrix.detMonoidHom |>.ne_zero
  let u (i : Fin e) := (b i).val
  have convertGram : (Matrix.of fun i j ↦ u i ⬝ᵥ N *ᵥ u j)=G := by
    ext i j; rw [Matrix.of_apply,Matrix.dotProduct_mulVec]; rfl
  obtain ⟨U,V,g,ng,eq⟩ := symmetricPencil_minorLeadingBlock M N sym u u
    (fun i ↦ (b i).property) (fun i ↦ (b i).property) (convertGram ▸ nonzero)
  have size := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at size
  let I := Fin e ⊕ Fin M.rank
  let j : Fin n ≃ I := Fintype.equivOfCardEq (by
    simp only [I,Fintype.card_sum,Fintype.card_fin]
    exact size.symm.trans (Nat.add_comm ..))
  let a := (U.submatrix j id).det*(Vᵀ.submatrix id j).det
  have value (Z : Mat k n) : (U*Z*Vᵀ).det=a*Z.det := by
    rw [←det_submatrix_equiv_self j (U*Z*Vᵀ),
      show (U*Z*Vᵀ).submatrix j j=U.submatrix j id*Z*(Vᵀ.submatrix id j) from rfl,det_mul,det_mul]
    dsimp only [a]
    ring
  have pol : (X (0:Fin 1))^e*g=C a*affinePencilDet M N := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul,map_pow,eval_X,map_mul,eval_C,affinePencilDet_eval,←eq]
    exact value _
  obtain ⟨h,hq⟩ := heavy
  have more : q=e+(q-e-1)+1 := by change e<q at mult; omega
  have product : (X (0:Fin 1))^e*g=(X 0)^e*(X 0*(C a*(X 0)^(q-e-1)*h)) := by
    rw [pol,hq,show (X (0:Fin 1) : Poly k 1)^q=(X 0)^e*(X 0)^(q-e-1)*X 0 by
      conv_lhs => rw [more,pow_succ,pow_add]]
    ring
  have div := mul_left_cancel₀ (pow_ne_zero e (X_ne_zero (0:Fin 1))) product
  exact ng (by rw [div,map_mul,eval_X,Pi.zero_apply,zero_mul])

/-- These are all possible pairs consisting of the rank at the repeated
root and the rank of the second member on its kernel. -/
theorem symmetricPencil_heavyRoot_ranks [Infinite k] (M N : Mat k n) (sym : M.IsSymm)
    (size : n=4 ∨ n=5) (minRank : 3≤M.rank) (heavy : (X (0:Fin 1))^(n-1)∣affinePencilDet M N) :
    let s := finrank k M.mulVecLin.ker-finrank k (restrictedMatrixRadical N M.mulVecLin.ker)
    (n=4 ∧ M.rank=3 ∧ s=0) ∨
    (n=5 ∧ ((M.rank=4 ∧ s=0) ∨ (M.rank=3 ∧ (s=0 ∨ s=1)))) := by
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dim
  have positive := symmetricPencil_heavyRoot_kernel M N sym heavy (by omega)
  have le := Submodule.finrank_mono (show restrictedMatrixRadical N M.mulVecLin.ker≤M.mulVecLin.ker from inf_le_left)
  have ranks {b r t u : ℕ} (sz : b=4 ∨ b=5) (lo : 3≤r) (sum : r+t=b) (pos : 0<u) (sub : u≤t) :
      (b=4 ∧ r=3 ∧ t-u=0) ∨ (b=5 ∧ ((r=4 ∧ t-u=0) ∨ (r=3 ∧ (t-u=0 ∨ t-u=1)))) := by omega
  exact ranks size minRank dim positive le

end DimensionGrowth
