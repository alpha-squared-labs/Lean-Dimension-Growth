/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianCongruence
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! Gauss sums and isotropic lines of the given Hermitian matrix,
computed in its original extension-field coordinates. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical LinearAlgebra.Projectivization
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def hermitianBaseProjection (k E : Type) [Field k] [Field E] [Algebra k E] : E →ₗ[k] k :=
  ((Algebra.linearMap k E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k E).injective)).choose

omit [Fintype k] [Fintype E] in
theorem hermitianBaseProjection_algebraMap (x : k) :
    hermitianBaseProjection k E (algebraMap k E x)=x :=
  DFunLike.congr_fun ((Algebra.linearMap k E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k E).injective)).choose_spec x

def hermitianMatrixValue {n : ℕ} (A : Mat E n) (x : Vec E n) : k :=
  hermitianBaseProjection k E (hermitianMatrixPair (k:=k) A x x)

theorem hermitianMatrixValue_frame {n : ℕ} (deg : finrank k E=2) (A P : Mat E n) (a : Vec k n)
    (eq : hermitianAdjoint k P*A*P=diagonal (algebraMap k E ∘ a)) (x : Vec E n) :
    hermitianMatrixValue (k:=k) A (P *ᵥ x)=hermitianDiagonalValue a x := by
  rw [hermitianMatrixValue,hermitianMatrixPair_congruence,eq,hermitianMatrixPair_diagonal deg,
    hermitianBaseProjection_algebraMap]

theorem hermitianMatrixValue_lift {n : ℕ} (deg : finrank k E=2) (A : Mat E n)
    (fixed : hermitianAdjoint k A=A) (x : Vec E n) :
    algebraMap k E (hermitianMatrixValue (k:=k) A x)=hermitianMatrixPair (k:=k) A x x := by
  obtain ⟨P,a,nz,eq,_⟩ := determinantHermitian_diagonalization deg A fixed
  obtain ⟨y,rfl⟩ := Finite.surjective_of_injective (Matrix.mulVec_injective_of_det_ne_zero nz) x
  rw [hermitianMatrixValue_frame deg A P a eq,hermitianMatrixPair_congruence,eq,hermitianMatrixPair_diagonal deg]

theorem determinantHermitian_matrixGauss {n : ℕ} (deg : finrank k E=2) (ψ : AddChar k ℂ)
    (nt : ψ≠1) (s : k) (snz : s≠0) (A : Mat E n) (fixed : hermitianAdjoint k A=A) :
    let q : ℂ := Fintype.card k
    (∑ x : Vec E n,ψ (s*hermitianMatrixValue (k:=k) A x))=(q^2)^(n-A.rank)*(-q)^A.rank := by
  intro q
  obtain ⟨P,a,nz,eq,rank⟩ := determinantHermitian_diagonalization deg A fixed
  have inj := Matrix.mulVec_injective_of_det_ne_zero nz
  let e := Equiv.ofBijective P.mulVec ⟨inj,Finite.surjective_of_injective inj⟩
  rw [←Equiv.sum_comp e]
  change (∑ x : Vec E n,ψ (s*hermitianMatrixValue (k:=k) A (P *ᵥ x)))=_
  simp_rw [hermitianMatrixValue_frame deg A P a eq,determinantHermitian_diagonalSum deg ψ nt]
  simp only [mul_eq_zero,snz,false_or]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,rank]
  have split := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i ↦ a i=0)
  rw [rank,Finset.card_univ,Fintype.card_fin] at split
  rw [show (Finset.univ.filter (fun i ↦ a i=0)).card=n-A.rank by omega]

/-- Isotropic extension-field lines of an arbitrary Frobenius-fixed
ternary matrix, with rank computed on the original matrix. -/
theorem determinantHermitian_matrixIsotropicLines (deg : finrank k E=2) (ψ : AddChar k ℂ)
    (nt : ψ≠1) (A : Mat E 3) (fixed : frobeniusAdj (k:=k) A=A) :
    let q := Fintype.card k
    Nat.card {p : ℙ E (Vec E 3) // hermitianMatrixPair (k:=k) A p.rep p.rep=0}=
      if A.rank=3 then q^3+1 else if A.rank=2 then q^3+q^2+1
      else if A.rank=1 then q^2+1 else q^4+q^2+1 := by
  intro q
  obtain ⟨P,a,nz,eq,rank⟩ := determinantHermitian_diagonalization deg A fixed
  have inj := Matrix.mulVec_injective_of_det_ne_zero nz
  let e := Equiv.ofBijective P.mulVec ⟨inj,Finite.surjective_of_injective inj⟩
  let Q := hermitianMatrixValue (k:=k) A
  have transform (x : Vec E 3) : Q (e x)=hermitianDiagonalValue a x := hermitianMatrixValue_frame deg A P a eq x
  have zero (x : Vec E 3) : hermitianMatrixPair (k:=k) A x x=0 ↔ Q x=0 := by
    rw [←hermitianMatrixValue_lift deg A fixed,map_eq_zero]
  have homogeneous (x : Vec E 3) (c : E) : Q (c • x)=Algebra.norm k c*Q x := by
    obtain ⟨y,rfl⟩ := e.surjective x
    have linear : c • e y=e (c • y) := (P.mulVecLin.map_smul c y).symm
    rw [linear,transform,transform,hermitianDiagonalValue_smul]
  have zeroVec : Q 0=0 := by change hermitianBaseProjection k E (_ ⬝ᵥ A *ᵥ 0)=0; simp
  have orbit := hermitianHomogeneous_vectorLineCount _ zeroVec homogeneous
  have diagonalOrbit := determinantHermitian_vectorLineCount (E:=E) a
  have vectors : (Finset.univ.filter (fun x : Vec E 3 ↦ Q x=0)).card=
      (Finset.univ.filter (fun x : Vec E 3 ↦ hermitianDiagonalValue a x=0)).card := by
    have perm := Equiv.sum_comp e (fun x : Vec E 3 ↦ if Q x=0 then (1:ℕ) else 0)
    simpa only [transform,Finset.sum_boole,Nat.cast_id] using perm.symm
  have lines : Nat.card {p : ℙ E (Vec E 3) // Q p.rep=0}=hermitianDiagonalIsotropicLines a E := by
    apply Nat.eq_of_mul_eq_mul_right (by have := Fintype.one_lt_card (α:=E); omega : 0<Fintype.card E-1)
    exact Nat.add_right_cancel (orbit.symm.trans (vectors.trans diagonalOrbit))
  simp_rw [zero]
  rw [lines,determinantHermitian_ternaryIsotropicLines deg ψ nt,rank]

end DimensionGrowth
