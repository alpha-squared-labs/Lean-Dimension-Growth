/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitKernels
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitFlagCounts
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedTrace

/-! The exact centered Fourier transform of one split singular-matrix
indicator. The four frequencies are distinguished by the rank of the
trace-dual matrix; the zero-frequency term includes the centering. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def determinantSplitSingle (ψ : AddChar k ℂ) (A : Mat k 3) : ℂ :=
  ∑ X : Mat k 3,((if X.det=0 then (1:ℂ) else 0)-(Fintype.card k : ℂ)⁻¹)*ψ ((A*X).trace)

theorem determinantSplit_singleKernel (ψ : AddChar k ℂ) (nt : ψ≠1) (A : Mat k 3) (W : Submodule k (Vec k 3)) :
    (∑ X : Mat k 3,if W≤X.mulVecLin.ker then ψ ((A*X).trace) else 0)=
      if A.mulVecLin.range≤W then (Fintype.card k : ℂ)^(3*(3-finrank k W)) else 0 := by
  let K := ternaryMatrixFrame k
  let V := determinantKernelSpace K.toLinearMap W
  let f := ((matrixTraceFunctional A).comp K.toLinearMap).comp V.subtype
  have subSum : (∑ x : Vec k 9, if x∈V then ψ ((A*K x).trace) else 0)=∑ x : V, ψ (f x) := by
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (p:=fun x ↦ x∈V) (fun _ ↦ by simp) _
  have support : f=0 ↔ A.mulVecLin.range≤W := by
    rw [←determinantSplit_traceAnnihilator]
    refine ⟨fun zero X kill ↦ ?_,fun van ↦ LinearMap.ext fun x ↦ van (K x.val) x.2⟩
    have mem : K.symm X∈V := by
      change W≤(K (K.symm X)).mulVecLin.ker
      rwa [K.apply_symm_apply]
    have v := DFunLike.congr_fun zero (⟨K.symm X,mem⟩ : V)
    change (A*K (K.symm X)).trace=0 at v
    rwa [K.apply_symm_apply] at v
  rw [←Equiv.sum_comp K.toEquiv]
  change (∑ x : Vec k 9, if x∈V then ψ ((A*K x).trace) else 0)=_
  rw [subSum,sum_char_linear ψ nt,Module.card_eq_pow_finrank (K:=k) (V:=V),Nat.cast_pow]
  simp only [support,V,K,determinantSplit_kernelDimension]

theorem determinantSplit_singleFlags (ψ : AddChar k ℂ) (nt : ψ≠1) (A : Mat k 3) :
    let q : ℂ := Fintype.card k
    let R := A.mulVecLin.range
    determinantSplitSingle ψ A=(determinantContainingFlags R 1 : ℂ)*q^6-
      (determinantContainingFlags R 2 : ℂ)*q^4 + q^3-(if R=⊥ then q^8 else 0) := by
  intro q R
  let w := determinantKernelWeight k k
  let idx (B : Submodule k (Vec k 3)) (r : ℕ) : ℂ := if finrank k B=r ∧ R≤B then 1 else 0
  have expanded : determinantSplitSingle ψ A=∑ B : Submodule k (Vec k 3),
      w B*(if R≤B then q^(3*(3-finrank k B)) else 0) := by
    unfold determinantSplitSingle
    simp_rw [determinant_kernelWeightSum k,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have term (X : Mat k 3) : (if B≤X.mulVecLin.ker then determinantKernelWeight k k B else 0)*ψ ((A*X).trace)=
        w B*(if B≤X.mulVecLin.ker then ψ ((A*X).trace) else 0) := by
      by_cases kill : B≤X.mulVecLin.ker <;> simp [kill,w]
    simp_rw [term,←Finset.mul_sum,determinantSplit_singleKernel ψ nt]
    rfl
  have qnz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have center : q⁻¹*q^9=q^8 := by rw [show q^9=q*q^8 by ring,←mul_assoc,inv_mul_cancel₀ qnz,one_mul]
  have term (B : Submodule k (Vec k 3)) : w B*(if R≤B then q^(3*(3-finrank k B)) else 0)=
      idx B 1*q^6-idx B 2*q^4+(if B=⊤ then q^3 else 0)-
      (if B=⊥ then (if R=⊥ then q^8 else 0) else 0) := by
    have top : B=⊤ ↔ finrank k B=3 := by
      refine ⟨fun eq ↦ eq ▸ (finrank_top k (Vec k 3)).trans (finrank_fin_fun k),fun dim ↦ ?_⟩
      exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,finrank_fin_fun,dim])
    have bot : B=⊥ ↔ finrank k B=0 := Submodule.finrank_eq_zero.symm
    by_cases contain : R≤B
    · have iff (z : finrank k B=0) : R=⊥ := le_bot_iff.mp ((bot.mpr z) ▸ contain)
      have dim : finrank k B≤3 := (Submodule.finrank_le B).trans_eq (finrank_fin_fun k)
      change determinantKernelWeight k k B*_=_
      simp only [determinantKernelWeight,idx,contain,and_true,ite_true,top,bot]
      interval_cases hr : finrank k B
      · simp only [iff rfl,ite_true,show (0:ℕ)≠1 by decide,show (0:ℕ)≠2 by decide,show (0:ℕ)≠3 by decide,
          ite_false,mul_zero,sub_zero,add_zero,zero_mul,zero_sub,neg_mul]
        exact congrArg Neg.neg center
      all_goals norm_num [q]
      ring
    · have neTop : B≠⊤ := fun eq ↦ contain (eq ▸ le_top)
      have neBot : R≠⊥ := fun eq ↦ contain (eq ▸ bot_le)
      simp [idx,contain,neTop,neBot]
  have count (r : ℕ) : (∑ B : Submodule k (Vec k 3),idx B r)=(determinantContainingFlags R r : ℂ) := by
    simp only [idx,Finset.sum_boole,determinantContainingFlags,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [expanded]
  simp_rw [term]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,count,count]
  simp

theorem determinantSplit_singleByRank (ψ : AddChar k ℂ) (nt : ψ≠1) (A : Mat k 3) :
    let q : ℂ := Fintype.card k
    determinantSplitSingle ψ A=
      if A.rank=3 then q^3 else if A.rank=2 then q^3-q^4 else
        if A.rank=1 then q^6-(q+1)*q^4+q^3 else q^7-q^5-q^4+q^3 := by
  intro q
  rw [determinantSplit_singleFlags ψ nt,determinantContainingFlags_lines,determinantContainingFlags_planes]
  simp only [←Submodule.finrank_eq_zero,finrank_range_mulVecLin]
  have dim : A.rank≤3 := A.rank_le_width
  interval_cases hr : A.rank <;> norm_num [Finset.sum_range_succ,q] <;> ring


/-- The intrinsic matrix formula is the ordinary single transform in
every original split coordinate frame, for its given trace frequency. -/
theorem matrixPresentation_splitSingle (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat k 3)
    (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (l : Vec k 9) (A : Mat k 3)
    (trace : ∀ x,dot l x=(A*U x).trace) :
    singleFT ψ (centered F Set.univ) l=determinantSplitSingle ψ A := by
  have image : Set.range U=Set.univ := by
    simpa only [finrank_self,show ¬(1:ℕ)=2 by decide,false_implies,zero_mul,trace_zero,true_and,
      Set.ofPred_true] using pres.2.1
  let e := Equiv.ofBijective U ⟨pres.1,Set.range_eq_univ.mp image⟩
  obtain ⟨c,nonzero,evaluate⟩ := pres.2.2.2
  have hit (x : Vec k 9) : MvPolynomial.eval x F=0 ↔ (U x).det=0 := by
    have formula : MvPolynomial.eval x F=c*(U x).det := evaluate x
    rw [formula,mul_eq_zero]
    exact or_iff_right nonzero
  unfold singleFT determinantSplitSingle
  rw [←Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro x _
  simp only [centered,Set.mem_univ,ite_true,hit,trace]
  rfl

end DimensionGrowth
