/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianZeroSlice

/-! The zero matrix frequency from orthogonality on the first
diagonal line, and the resulting full one-factor spectrum in the
original coordinates of every quadratic presentation. -/

public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

theorem determinantHermitian_zeroSingle (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let q : ℂ := Fintype.card k
    hermitianDetFourier ψ (0:Mat E 3) (1-q⁻¹) (-q⁻¹)= -q^7+2*q^6-q^5+q^4-q^3 := by
  intro q
  let A (b : k) := hermitianDiagonalMatrix E (Fin.cons b (0:Vec k 2))
  let D (b : k) := hermitianDetFourier ψ (A b) (1-q⁻¹) (-q⁻¹)
  let weight (c : k) (u : Vec E 2) (X : HermitianResidue k E 2) : ℂ :=
    (if (hermitianBorder c u X.val).det=0 then 1 else 0)-q⁻¹
  let S (c : k) := ∑ u : Vec E 2,∑ X : HermitianResidue k E 2,weight c u X
  have nulldiag : hermitianDiagonalMatrix E (0:Vec k 2)=0 := by simp [hermitianDiagonalMatrix,Function.comp_def]
  have expand (b : k) : D b=∑ c : k,S c*ψ (b*c) := by
    change hermitianDetFourier ψ (A b) (1-q⁻¹) (-q⁻¹)=_
    unfold hermitianDetFourier
    rw [←Equiv.sum_comp (hermitianBorderEquiv (n:=2) deg),Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    change (if (hermitianBorder c u X.val).det=0 then 1-q⁻¹ else -q⁻¹)*
      ψ (hermitianBaseProjection k E (A b*hermitianBorder c u X.val).trace)=_
    simp only [A,hermitianBorder_trace,nulldiag,zero_mul,trace_zero,map_zero,add_zero,weight]
    split_ifs <;> simp
  have slice : S 0=q^4*(1-q⁻¹) := by
    simp only [S,weight,q,hermitianBorder_zeroSlice deg,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have spectral : (∑ b : k,D b)=S 0*q := by
    simp_rw [expand]; rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt)]
    have orth (c : k) : S c*((if c=0 then Fintype.card k else 0:ℕ):ℂ)=if c=0 then S 0*q else 0 := by
      by_cases z : c=0 <;> simp [z,q]
    simp only [orth,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have tail (b : k) (nz : b≠0) : D b=q^2*(q^4-q^3+q^2-q) := by
    dsimp only [D,A]
    rw [determinantHermitian_fourierRecursion deg ψ nt b nz,nulldiag,hermitianDetFourier_twoZero deg ψ]
    dsimp [q]; ring
  have axis : A 0=0 := by
    have zero : Fin.cons (α:=fun _ : Fin 3 ↦ k) (0:k) (0:Vec k 2)=0 := by funext i; induction i using Fin.cases <;> rfl
    simp [A,zero,hermitianDiagonalMatrix,Function.comp_def]
  have count := hermitianSum_exceptZero D (D 0) _ rfl tail
  change (∑ b : k,D b)=hermitianDetFourier ψ (A 0) (1-q⁻¹) (-q⁻¹)+(q-1)*(q^2*(q^4-q^3+q^2-q)) at count
  have qnz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [spectral,slice,axis] at count
  have last : q^4*(1-q⁻¹)*q=q^5-q^4 := by field_simp
  rw [last] at count
  linear_combination -count

/-- Complete centered single transform on the original nine variables.
The rank is that of the trace representative over the quadratic field. -/
theorem matrixPresentation_hermitianSingleByRank (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ)
    (l : Vec k 9) (A : Mat E 3) (nt : ψ≠1) (fixed : frobeniusAdj (k:=k) A=A)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) :
    let q : ℂ := Fintype.card k
    singleFT ψ (centered F Set.univ) l=if A=0 then -q^7+2*q^6-q^5+q^4-q^3
      else if A.rank=1 then q^6-q^5+q^4-q^3 else if A.rank=2 then q^4-q^3 else -q^3 := by
  intro q
  rw [matrixPresentation_hermitianSingle deg F U pres ψ l A trace]
  by_cases z : A=0
  · subst A
    simpa only [ite_true] using determinantHermitian_zeroSingle deg ψ nt
  rw [ite_eq_right z,determinantHermitian_nonzeroSingleByRank deg ψ nt A fixed z]
  rw [show (1-(Fintype.card k:ℂ)⁻¹)-(-(Fintype.card k:ℂ)⁻¹)=1 by ring,one_mul]

end DimensionGrowth
