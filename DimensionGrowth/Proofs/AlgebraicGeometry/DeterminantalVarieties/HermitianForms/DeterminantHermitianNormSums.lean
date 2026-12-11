/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness

/-! Additive sums of quadratic-extension norms, and the resulting
count of the zero vectors of every diagonal Hermitian form. Summing
also over the scalar parameter avoids any choice of norm cosets. -/

@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

theorem hermitianSum_exceptZero {k : Type} [Zero k] [Fintype k] (f : k → ℂ) (a b : ℂ) (zero : f 0=a) (rest : ∀ s≠0, f s=b) :
    (∑ s : k,f s)=a+((Fintype.card k:ℂ)-1)*b := by
  have v (s : k) : f s=(if s=0 then a-b else 0)+b := by
    by_cases hs : s=0
    · simp [hs,zero]
    · simp [hs,rest s hs]
  simp_rw [v,Finset.sum_add_distrib]
  simp
  ring

/-- The complete additive Gauss sum of a nonsingular one-dimensional
Hermitian form over the quadratic extension equals minus the residue size. -/
theorem determinantHermitian_normGauss (degree : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1) (a : k) :
    (∑ z : E, ψ (a*Algebra.norm k z))=
      if a=0 then (Fintype.card k:ℂ)^2 else -(Fintype.card k:ℂ) := by
  let q : ℂ := Fintype.card k
  let S (t : k) := ∑ z : E,ψ (t*Algebra.norm k z)
  have order : (Fintype.card E : ℂ)=q^2 := by
    have size := Module.card_eq_pow_finrank (K:=k) (V:=E)
    rw [degree] at size
    dsimp [q]
    exact_mod_cast size
  have zero : S 0=q^2 := by simpa [S] using order
  have constant (t : k) (nz : t≠0) : S t=S 1 := by
    obtain ⟨x,eq⟩ := FiniteField.norm_surjective k E t
    have xn : x≠0 := fun z ↦ nz ((z ▸ eq).symm.trans (Algebra.norm_zero ..))
    let e := Equiv.mulLeft₀ x xn
    have val (z : E) : ψ (t*Algebra.norm k z)=ψ (Algebra.norm k (e z)) := by
      change ψ (t*Algebra.norm k z)=ψ (Algebra.norm k (x*z))
      rw [(Algebra.norm k).map_mul,eq]
    change (∑ z : E,ψ (t*Algebra.norm k z))=_
    simp_rw [val]
    simpa [S] using Equiv.sum_comp e (fun z : E ↦ ψ (Algebra.norm k z))
  have total : (∑ t : k,S t)=q := by
    change (∑ t : k,∑ z : E,ψ (t*Algebra.norm k z))=_
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt)]
    simp [Algebra.norm_eq_zero_iff,q]
  have exp := hermitianSum_exceptZero S (q^2) (S 1) zero constant
  have n1 : q-1≠0 := sub_ne_zero.mpr (by dsimp [q]; exact_mod_cast (Fintype.one_lt_card (α:=k)).ne')
  have cancel : (q-1)*(S 1+q)=0 := by linear_combination total-exp
  have exactSum := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp cancel).resolve_left n1)
  by_cases z : a=0
  · simpa only [z,ite_true] using zero
  · simpa only [z,ite_false] using (constant a z).trans exactSum

def hermitianDiagonalValue {n : ℕ} (a : Vec k n) (x : Vec E n) : k := ∑ i,a i*Algebra.norm k (x i)

theorem determinantHermitian_diagonalSum {n : ℕ} (degree : finrank k E=2) (ψ : AddChar k ℂ)
    (nt : ψ≠1) (a : Vec k n) (s : k) :
    (∑ x : Vec E n,ψ (s*hermitianDiagonalValue a x))=
      ∏ i,if s*a i=0 then (Fintype.card k:ℂ)^2 else -(Fintype.card k:ℂ) := by
  have expand (x : Vec E n) (D : Finset (Fin n)) :
      ψ (∑ i∈D,s*(a i*Algebra.norm k (x i)))=∏ i∈D,ψ ((s*a i)*Algebra.norm k (x i)) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,AddChar.map_add_eq_mul,ih,mul_assoc]
  calc
    _ = ∑ x : Vec E n,∏ i,ψ ((s*a i)*Algebra.norm k (x i)) := Finset.sum_congr rfl fun x _ ↦ by
      rw [hermitianDiagonalValue,Finset.mul_sum,expand]
    _ = ∏ i,∑ z : E,ψ ((s*a i)*Algebra.norm k z) := (Fintype.prod_sum (fun (i : Fin n) (t : E) ↦ ψ ((s*a i)*Algebra.norm k t))).symm
    _ = _ := Finset.prod_congr rfl fun i _ ↦ determinantHermitian_normGauss degree ψ nt (s*a i)

/-- Scalar orthogonality counts the isotropic vectors, including zero.
The coefficients may vanish, so this also applies to degenerate forms. -/
theorem determinantHermitian_zeroVectors {n : ℕ} (degree : finrank k E=2) (ψ : AddChar k ℂ)
    (nt : ψ≠1) (a : Vec k n) :
    let q : ℂ := Fintype.card k
    q*((Finset.univ.filter (fun x : Vec E n ↦ hermitianDiagonalValue a x=0)).card:ℂ)=
      (q^2)^n+(q-1)*(∏ i,if a i=0 then q^2 else -q) := by
  intro q
  let S (t : k) := ∑ x : Vec E n,ψ (t*hermitianDiagonalValue a x)
  have z : S 0=(q^2)^n := by
    simpa [S,q] using determinantHermitian_diagonalSum (E:=E) degree ψ nt a 0
  have constant (s : k) (nz : s≠0) : S s=∏ i,if a i=0 then q^2 else -q := by
    simpa only [mul_eq_zero,nz,false_or,q] using determinantHermitian_diagonalSum (E:=E) degree ψ nt a s
  have orth : (∑ s : k,S s)=q*((Finset.univ.filter (fun x : Vec E n ↦ hermitianDiagonalValue a x=0)).card:ℂ) := by
    change (∑ s : k,∑ x : Vec E n,ψ (s*hermitianDiagonalValue a x))=_
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt)]
    simp only [Nat.cast_ite,Nat.cast_zero,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,q,mul_comm]
  exact orth.symm.trans (hermitianSum_exceptZero S _ _ z constant)

end DimensionGrowth
