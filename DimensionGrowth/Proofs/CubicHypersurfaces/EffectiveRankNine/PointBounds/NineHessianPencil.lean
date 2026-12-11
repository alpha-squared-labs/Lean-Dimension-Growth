/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! The determinantal coefficient used for a nine-variable Hessian.
A nondegenerate minor of the varying form on the kernel of the
constant member extends an invertible minor of the latter. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {n : ℕ}

omit [Infinite k] in
/-- Removing the parameter from each of the e kernel rows leaves
a polynomial with nonzero constant term. The row and column frames
are independent of the parameter. -/
theorem symmetricPencil_minorLeadingBlock (M N : Mat k n) (sym : M.IsSymm) {e : ℕ}
    (u v : Fin e → Vec k n) (ku : ∀ i, M *ᵥ u i=0) (kv : ∀ i, M *ᵥ v i=0)
    (det : (Matrix.of fun i j ↦ u i ⬝ᵥ N *ᵥ v j).det≠0) :
    ∃ (U V : Matrix (Fin e ⊕ Fin M.rank) (Fin n) k) (g : Poly k 1), eval 0 g≠0 ∧
      ∀ s : Vec k 1, (U*(M+s 0 • N)*Vᵀ).det=(s 0)^e*eval s g := by
  classical
  let r := M.rank
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor M r).mp le_rfl
  let I := Fin e ⊕ Fin r
  let U : Matrix I (Fin n) k := Matrix.of (Sum.elim u (fun i ↦ Pi.single (a i) 1))
  let V : Matrix I (Fin n) k := Matrix.of (Sum.elim v (fun i ↦ Pi.single (b i) 1))
  let block (A : Mat k n) := U*A*Vᵀ
  have entry (A : Mat k n) (i j : I) : block A i j=U i ⬝ᵥ A *ᵥ V j := by
    rw [Matrix.dotProduct_mulVec]; rfl
  have first (i : Fin e) (j : I) : block M (.inl i) j=0 := by
    rw [entry,show U (.inl i)=u i from rfl,sym.dotProduct_mulVec_comm,ku,dotProduct_zero]
  have left (i : I) (j : Fin e) : block M i (.inl j)=0 := by
    rw [entry,show V (.inl j)=v j from rfl,kv,dotProduct_zero]
  have corner (i j : Fin r) : block M (.inr i) (.inr j)=M (a i) (b j) := by
    rw [entry]
    change Pi.single (a i) 1 ⬝ᵥ M *ᵥ Pi.single (b j) 1=_
    rw [single_one_dotProduct,mulVec_single_one]; rfl
  let D : Matrix I I (Poly k 1) := Matrix.of (Sum.elim
    (fun i j ↦ C (block N (.inl i) j))
    (fun i j ↦ C (block M (.inr i) j)+X (0:Fin 1)*C (block N (.inr i) j)))
  let upper : Matrix (Fin e) (Fin r) k := Matrix.of fun i j ↦ block N (.inl i) (.inr j)
  have atZero : (eval (0 : Vec k 1)).mapMatrix D=fromBlocks (Matrix.of fun i j ↦ u i ⬝ᵥ N *ᵥ v j) upper 0 (M.submatrix a b) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change (eval (0 : Vec k 1)) (C (block N (.inl i) (.inl j)))=u i ⬝ᵥ N *ᵥ v j
      rw [eval_C,entry]
      rfl
    · simp [D,upper]
    · simp [D,left]
    · simp [D,corner]
  refine ⟨U,V,D.det,?_,?_⟩
  · rw [(eval (0 : Vec k 1)).map_det,atZero,det_fromBlocks_zero₂₁]
    exact mul_ne_zero det minor
  intro s
  let c : I → k := Sum.elim (fun _ ↦ s 0) (fun _ ↦ 1)
  have pencil : block (M+s 0 • N)=block M+s 0 • block N := by simp [block,Matrix.mul_add,Matrix.add_mul]
  have scaled : block (M+s 0 • N)=diagonal c*(eval s).mapMatrix D := by
    rw [pencil]; ext i j
    rcases i with i|i
    · simp [D,c,first]
    · simp [D,c]
  change (block (M+s 0 • N)).det=_
  rw [scaled,det_mul,det_diagonal,Fintype.prod_sum_type,(eval s).map_det]
  simp [c]

private theorem pencil_with_kernel_minor (M N : Mat k n) (sym : M.IsSymm) {e : ℕ}
    (u v : Fin e → Vec k n) (ku : ∀ i, M *ᵥ u i=0) (kv : ∀ i, M *ᵥ v i=0)
    (det : (Matrix.of fun i j ↦ u i ⬝ᵥ N *ᵥ v j).det≠0) :
    ∃ t : k, t≠0 ∧ M.rank+e≤(M+t • N).rank := by
  classical
  obtain ⟨U,V,g,nonzero,eq⟩ := symmetricPencil_minorLeadingBlock M N sym u v ku kv det
  have ng : g≠0 := fun z ↦ nonzero (by rw [z,map_zero])
  obtain ⟨s,good⟩ : ∃ s : Vec k 1, eval s (X 0*g)≠0 := by
    by_contra! vanish
    exact mul_ne_zero (X_ne_zero 0) ng (MvPolynomial.funext fun x ↦ (vanish x).trans (map_zero _).symm)
  rw [map_mul,eval_X] at good
  have full : (U*(M+s 0 • N)*Vᵀ).det≠0 := (eq s) ▸ mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul good)) (right_ne_zero_of_mul good)
  have cap := (Matrix.rank_mul_le_left (U*(M+s 0 • N)) Vᵀ).trans (Matrix.rank_mul_le_right U _)
  rw [rank_of_det_ne_zero full,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at cap
  exact ⟨s 0,left_ne_zero_of_mul good,(Nat.add_comm ..).trans_le cap⟩

/-- The generic pencil rank gains at least the bilinear rank of N
on any subspace of the kernel of M, in the original ambient space. -/
theorem symmetricPencil_rankGain (M N : Mat k n) (sym : M.IsSymm) (W : Submodule k (Vec k n))
    (dead : W≤M.mulVecLin.ker) :
    ∃ t : k, t≠0 ∧ M.rank+(finrank k W-finrank k (restrictedMatrixRadical N W))≤(M+t • N).rank := by
  let b := finBasis k W
  let B : Matrix (Fin n) (Fin (finrank k W)) k := Matrix.of fun i j ↦ (b j).val i
  have cols : B.col=W.subtype ∘ b := rfl
  have inj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_iff.mpr
    (cols ▸ b.linearIndependent.map' W.subtype W.ker_subtype)
  have range : B.mulVecLin.range=W := by
    rw [B.range_mulVecLin,cols,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,W.range_subtype]
  have dim := flagFrame_gramRank B N inj
  rw [range] at dim
  let G := Bᵀ*N*B
  obtain ⟨p,q,minor⟩ := (flagFrame_rank_iff_minor G _).mp (show finrank k W-finrank k (restrictedMatrixRadical N W)≤G.rank by
    change _≤(Bᵀ*N*B).rank; omega)
  let u i := (b (p i)).val
  let v i := (b (q i)).val
  have gram : (Matrix.of fun i j ↦ u i ⬝ᵥ N *ᵥ v j)=G.submatrix p q := by
    ext i j; rw [Matrix.of_apply,Matrix.dotProduct_mulVec]; rfl
  exact pencil_with_kernel_minor M N sym u v (fun i ↦ dead (b (p i)).property) (fun i ↦ dead (b (q i)).property)
    (gram ▸ minor)

end DimensionGrowth
