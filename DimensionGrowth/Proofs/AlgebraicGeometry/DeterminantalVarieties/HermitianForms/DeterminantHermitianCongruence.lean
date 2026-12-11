/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianLines
public import DimensionGrowth.Statements.FiniteModels
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Diagonalization of the actual Frobenius-fixed frequency matrix,
including singular frequencies, over the coefficient field. The
diagonal entries descend to the residue field and their support is
the matrix rank over the quadratic extension. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

abbrev hermitianConj (k E : Type) [Field k] [Fintype k] [Field E] [Algebra k E] : E →+* E :=
  (FiniteField.frobeniusAlgHom k E).toRingHom

def hermitianAdjoint (k : Type) [Field k] [Fintype k] {E : Type} [Field E] [Algebra k E]
    {m n : ℕ} (M : Matrix (Fin m) (Fin n) E) : Matrix (Fin n) (Fin m) E := (M.map (hermitianConj k E))ᵀ

theorem hermitianConj_involutive (deg : finrank k E=2) : Function.Involutive (hermitianConj k E) := by
  intro x
  change (x^Fintype.card k)^Fintype.card k=x
  rw [←pow_mul,←pow_two,←deg,←Module.card_eq_pow_finrank,FiniteField.pow_card]

theorem hermitianConj_norm (deg : finrank k E=2) (x : E) :
    algebraMap k E (Algebra.norm k x)=hermitianConj k E x*x := by
  rw [FiniteField.algebraMap_norm_eq_pow,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K:=k) (V:=E),deg,←Nat.geomSum_eq Fintype.one_lt_card 2]
  simp [Finset.sum_range_succ,pow_add,mul_comm,hermitianConj]

def hermitianMatrixPair {n : ℕ} (A : Mat E n) (x y : Vec E n) : E :=
  (hermitianConj k E ∘ x) ⬝ᵥ (A *ᵥ y)

omit [Fintype E] in
theorem hermitianMatrixPair_congruence {n : ℕ} (A P : Mat E n) (x y : Vec E n) :
    hermitianMatrixPair (k:=k) A (P *ᵥ x) (P *ᵥ y)=
      hermitianMatrixPair (k:=k) (hermitianAdjoint k P*A*P) x y := by
  unfold hermitianMatrixPair hermitianAdjoint
  have comp : hermitianConj k E ∘ (P *ᵥ x)=P.map (hermitianConj k E) *ᵥ (hermitianConj k E ∘ x) :=
    funext ((hermitianConj k E).map_mulVec P x)
  rw [comp,←vecMul_transpose,dotProduct_mulVec,dotProduct_mulVec,vecMul_vecMul,vecMul_vecMul,
    ←Matrix.mul_assoc,←dotProduct_mulVec]

theorem hermitianMatrixPair_diagonal {n : ℕ} (deg : finrank k E=2) (a : Vec k n) (x : Vec E n) :
    hermitianMatrixPair (k:=k) (diagonal (algebraMap k E ∘ a)) x x=
      algebraMap k E (hermitianDiagonalValue a x) := by
  simp only [hermitianMatrixPair,mulVec_diagonal,Function.comp_apply,dotProduct,hermitianDiagonalValue,
    map_sum,map_mul,hermitianConj_norm deg]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Split off the kernel of a nonzero Hermitian linear functional and
induct. This is the sign-one specialization of TauCeti's orthogonal-basis
argument, using its general vanishing-on-the-diagonal lemma. -/
private theorem hermitian_orthogonalBasis {L V : Type} [Field L] [AddCommGroup V] [Module L V]
    [FiniteDimensional L V] {σ : L →+* L} {B : V →ₛₗ[σ] V →ₗ[L] L}
    (nt : ∃ z,σ z≠z) (swap : ∀ x y,B y x=σ (B x y)) :
    ∃ b : Basis (Fin (finrank L V)) L V,B.IsOrthoᵢ b := by
  obtain ⟨z,hz⟩ := nt
  suffices ∀ d,finrank L V=d → ∃ b : Basis (Fin d) L V,B.IsOrthoᵢ b from this _ rfl
  intro d dim
  induction d generalizing V with
  | zero => exact ⟨basisOfFinrankZero dim,fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩
  | succ d ih =>
    by_cases zero : B=0
    · subst B; exact ⟨(Module.finBasis L V).reindex (finCongr dim),fun _ _ _ ↦ rfl⟩
    obtain ⟨x,nz⟩ : ∃ x,B x x≠0 := by
      by_contra! vanish
      exact zero (LinearMap.eq_zero_of_forall_apply_self_eq_zero
        (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hz.symm)) vanish)
    let W := (B x).ker
    have surj : Function.Surjective (B x) := LinearMap.surjective_iff_ne_zero.mpr
      (fun eq ↦ nz (DFunLike.congr_fun eq x))
    have size := (B x).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self,dim] at size
    obtain ⟨b,hb⟩ := ih (B:=B.domRestrict₁₂ W W) (fun u v ↦ swap u v) (by dsimp [W]; omega)
    let b' := Basis.mkFinCons x b (by
      intro c y hy eq
      have val := congrArg (B x) eq
      rw [map_add,map_smul,LinearMap.mem_ker.mp hy,map_zero,smul_eq_mul,add_zero] at val
      exact (mul_eq_zero.mp val).resolve_right nz) (fun y ↦ ⟨-(B x y/B x x),by
        rw [LinearMap.mem_ker,map_add,map_smul,smul_eq_mul,neg_mul,div_mul_cancel₀ _ nz,add_neg_cancel]⟩)
    refine ⟨b',?_⟩
    rw [show (b' : Fin (d+1) → V)=_ from Basis.coe_mkFinCons ..]
    intro i j ij
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact (ij rfl).elim
    · exact (b _).property
    · rename_i j
      change B (b j).val x=0
      rw [swap,show B x (b j).val=0 from (b j).property,map_zero]
    · exact hb (fun eq ↦ ij (congrArg Fin.succ eq))

set_option maxHeartbeats 800000 in
theorem determinantHermitian_diagonalization {n : ℕ} (deg : finrank k E=2) (A : Mat E n)
    (fixed : hermitianAdjoint k A=A) :
    ∃ (P : Mat E n) (a : Vec k n), P.det≠0 ∧
      hermitianAdjoint k P*A*P=diagonal (algebraMap k E ∘ a) ∧
      (Finset.univ.filter (fun i ↦ a i≠0)).card=A.rank := by
  let σ := hermitianConj k E
  let B := Matrix.toLinearMapₛₗ₂' E σ (RingHom.id E) A
  have pair (x y : Vec E n) : B x y=hermitianMatrixPair (k:=k) A x y := by
    simp only [B,Matrix.toLinearMapₛₗ₂'_apply,RingHom.id_apply,smul_eq_mul,hermitianMatrixPair,
      Matrix.mulVec,dotProduct,Function.comp_apply,Finset.mul_sum,σ]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have entry (i j : Fin n) : σ (A i j)=A j i := congrFun (congrFun fixed j) i
  have inv (x : E) : σ (σ x)=x := hermitianConj_involutive deg x
  have swap (x y : Vec E n) : B y x=σ (B x y) := by
    simp only [B,Matrix.toLinearMapₛₗ₂'_apply,RingHom.id_apply,smul_eq_mul,map_sum,map_mul,inv,entry]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have nontriv : ∃ z : E,σ z≠z := by
    by_contra! all
    have one := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      (TauCeti.algebraMap_bijective_of_pow_card_eq_self (K:=k) (L:=E) all)
    omega
  obtain ⟨b₀,ortho⟩ := hermitian_orthogonalBasis nontriv swap
  let idx : Fin (finrank E (Vec E n)) ≃ Fin n := finCongr (finrank_fin_fun E)
  let b : Basis (Fin n) E (Vec E n) := b₀.reindex idx
  have along (i j : Fin n) (h : i≠j) : B (b i) (b j)=0 := by
    simp only [b,Basis.reindex_apply]
    exact ortho (i:=idx.symm i) (j:=idx.symm j) (fun eq ↦ h (idx.symm.injective eq))
  have base (i : Fin n) : B (b i) (b i)∈Set.range (algebraMap k E) :=
    (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap _).mp (by
      have eq := swap (b i) (b i)
      simpa only [σ,hermitianConj,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        FiniteField.coe_frobeniusAlgHom,Function.comp_apply] using eq.symm)
  choose a ha using base
  let std := Pi.basisFun E (Fin n)
  let P := std.toMatrix b
  have col (i j : Fin n) : P i j=b j i := rfl
  have pdet : P.det≠0 := by
    have unit := congrArg Matrix.det (std.toMatrix_mul_toMatrix_flip b)
    rw [det_mul,det_one] at unit
    exact left_ne_zero_of_mul_eq_one unit
  have gram (i j : Fin n) : (hermitianAdjoint k P*A*P) i j=B (b i) (b j) := by
    rw [pair]
    simp only [hermitianAdjoint,Matrix.mul_apply,transpose_apply,Matrix.map_apply,col,hermitianMatrixPair,
      dotProduct,Matrix.mulVec,Function.comp_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have diagonalEq : hermitianAdjoint k P*A*P=diagonal (algebraMap k E ∘ a) := by
    ext i j
    rw [gram]
    by_cases eq : i=j
    · subst j; simpa only [diagonal_apply_eq,Function.comp_apply] using (ha i).symm
    · rw [along i j eq,diagonal_apply_ne _ eq]
  have adjdet : (hermitianAdjoint k P).det≠0 := by
    rw [hermitianAdjoint,det_transpose]
    change ((hermitianConj k E).mapMatrix P).det≠0
    rw [←RingHom.map_det]
    exact fun eq ↦ pdet ((map_eq_zero _).mp eq)
  refine ⟨P,a,pdet,diagonalEq,?_⟩
  have rank := congrArg Matrix.rank diagonalEq
  rw [rank_mul_eq_left_of_det_ne_zero P _ pdet,rank_mul_eq_right_of_det_ne_zero _ _ adjdet,rank_diagonal] at rank
  simpa only [Function.comp_apply,map_ne_zero_iff _ (algebraMap k E).injective,Fintype.card_subtype] using rank.symm

end DimensionGrowth
