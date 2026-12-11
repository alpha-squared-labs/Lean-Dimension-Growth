/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightHessianBlock
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! A mixed minor of the actual opposite-scalar Hessian contains two
copies of an output minor and one binary pencil minor. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.MovingEightOpposite
variable {k : Type} [Field k]

/-- The coefficient group is isotropic and perpendicular to the pencil
group.  An invertible output minor can therefore be used twice, in
addition to a maximal minor of the form on the pencil group. -/
theorem bordered_rank {N a n x : ℕ} (A : Mat k N) (sym : A.IsSymm)
    (coeff : Fin a → Fin N) (normal : Fin n → Fin N) (pencil : Fin x → Fin N)
    (zero : ∀ i j, A (coeff i) (coeff j)=0)
    (perp : ∀ i j, A (coeff i) (pencil j)=0) :
    2*(A.submatrix coeff normal).rank+(A.submatrix pencil pencil).rank ≤ A.rank := by
  classical
  let J := A.submatrix coeff normal
  let D := A.submatrix pencil pencil
  obtain ⟨r,c,du⟩ := (flagFrame_rank_iff_minor J J.rank).mp le_rfl
  obtain ⟨s,t,dv⟩ := (flagFrame_rank_iff_minor D D.rank).mp le_rfl
  let I := Fin J.rank ⊕ (Fin D.rank ⊕ Fin J.rank)
  let rows : I → Fin N := Sum.elim (coeff ∘ r) (Sum.elim (pencil ∘ s) (normal ∘ c))
  let cols : I → Fin N := Sum.elim (normal ∘ c) (Sum.elim (pencil ∘ t) (coeff ∘ r))
  let L := A.submatrix rows cols
  let U := J.submatrix r c
  let V := D.submatrix s t
  let W := L.submatrix Sum.inr Sum.inr
  have first : L=fromBlocks U 0 (L.submatrix Sum.inr Sum.inl) W := by
    ext (i|i) (j|j)
    · rfl
    · rcases j with j|j
      · exact perp _ _
      · exact zero _ _
    · rfl
    · rfl
  have second : W=fromBlocks V 0 (W.submatrix Sum.inr Sum.inl) Uᵀ := by
    ext (i|i) (j|j)
    · rfl
    · exact (sym.apply _ _).trans (perp _ _)
    · rfl
    · exact sym.apply _ _
  have nonzero : L.det≠0 := by
    rw [first,det_fromBlocks_zero₁₂,second,det_fromBlocks_zero₁₂,det_transpose]
    exact mul_ne_zero du (mul_ne_zero dv du)
  have cap := rank_submatrix_le A rows cols
  change L.rank≤A.rank at cap
  rw [rank_of_det_ne_zero nonzero] at cap
  simpa [I,Fintype.card_sum,J,D,two_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using cap

end DimensionGrowth.MovingEightOpposite
