/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.ComputeDegree

/-! Binary singular matrices with trace minus one. At a fixed
projective image line, the free row gives one additive-character
orthogonality relation. Its coefficient is quadratic in the affine
coordinate of the image line. -/

@[expose] public noncomputable section
open Module Matrix Polynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def determinantBinaryTraceChart (p : (k×k)⊕k) : Mat k 2 :=
  match p with
  | .inl (t,s) => !![-1-s*t,s;t*(-1-s*t),t*s]
  | .inr s => !![0,0;s,-1]

theorem determinantBinary_traceCharts :
    Function.Bijective (fun p : (k×k)⊕k ↦
      (⟨determinantBinaryTraceChart p,by
        rcases p with ⟨t,s⟩|s <;> constructor <;> simp [determinantBinaryTraceChart,det_fin_two,trace_fin_two] <;> ring⟩ :
        {X : Mat k 2 // X.det=0 ∧ X.trace= -1})) := by
  let X := determinantBinaryTraceChart (k:=k)
  constructor
  · intro p r eq
    have same : X p=X r := congrArg Subtype.val eq
    have entry (i j : Fin 2) := congrFun (congrFun same i) j
    rcases p with ⟨t,s⟩|s <;> rcases r with ⟨w,z⟩|z
    · have row : s=z := entry 0 1
      subst z
      have dim : t=w := by
        by_cases zero : s=0
        · simpa [X,determinantBinaryTraceChart,zero] using entry 1 0
        · exact mul_right_cancel₀ zero (entry 1 1)
      rw [dim]
    · have row : s=0 := entry 0 1
      simpa [X,determinantBinaryTraceChart,row] using entry 0 0
    · have row : 0=z := entry 0 1
      simpa [X,determinantBinaryTraceChart,row.symm] using entry 0 0
    · exact congrArg Sum.inr (entry 1 0 : s=z)
  · rintro ⟨M,det,tr⟩
    rw [det_fin_two] at det
    rw [trace_fin_two] at tr
    by_cases row : M 0 1=0
    · rw [row,zero_mul,sub_zero] at det
      by_cases top : M 0 0=0
      · have low : M 1 1= -1 := by simpa only [top,zero_add] using tr
        refine ⟨.inr (M 1 0),Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
        fin_cases i <;> fin_cases j <;> simp [determinantBinaryTraceChart,top,row,low]
      · have low := (mul_eq_zero.mp det).resolve_left top
        have first : M 0 0= -1 := by simpa only [low,add_zero] using tr
        refine ⟨.inl (-M 1 0,0),Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
        fin_cases i <;> fin_cases j <;> simp [determinantBinaryTraceChart,first,row,low]
    · let t := M 1 1 / M 0 1
      have low : t*M 0 1=M 1 1 := div_mul_cancel₀ _ row
      have first : -1-M 0 1*t=M 0 0 := by rw [mul_comm,low]; linear_combination -tr
      have second : t*M 0 0=M 1 0 := by
        dsimp only [t]
        field_simp
        linear_combination det
      refine ⟨.inl (t,M 0 1),Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
      fin_cases i <;> fin_cases j <;> simp [determinantBinaryTraceChart,first,second,low]

variable [Fintype k]

def determinantBinaryTraceSlice (ψ : AddChar k ℂ) (B : Mat k 2) : ℂ :=
  ∑ X : Mat k 2,if X.det=0 ∧ X.trace= -1 then ψ ((B*X).trace) else 0

def determinantBinarySlope (B : Mat k 2) : Polynomial k :=
  C (B 1 0)+C (B 1 1-B 0 0)*X-C (B 0 1)*X^2

theorem determinantBinary_traceSpectrum (ψ : AddChar k ℂ) (nt : ψ≠1) (B : Mat k 2) :
    let q : ℂ := Fintype.card k
    determinantBinaryTraceSlice ψ B=q*((∑ t : k,if (determinantBinarySlope B).eval t=0 then ψ (-B 0 0-B 0 1*t) else 0)+
      (if B 0 1=0 then ψ (-B 1 1) else 0)) := by
  intro q
  let V := {X : Mat k 2 // X.det=0 ∧ X.trace= -1}
  let e : ((k×k)⊕k) ≃ V := Equiv.ofBijective _ determinantBinary_traceCharts
  have sub : determinantBinaryTraceSlice ψ B=∑ X : V,ψ ((B*X.val).trace) := by
    unfold determinantBinaryTraceSlice
    rw [←Finset.sum_filter]
    exact Finset.sum_subtype _ (fun x ↦ by simp) _
  have line (d a : k) : (∑ s : k,ψ (d+s*a))=q*(if a=0 then ψ d else 0) := by
    simp_rw [AddChar.map_add_eq_mul,←Finset.mul_sum,AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one nt)]
    split_ifs <;> simp [q,mul_comm]
  have finite (t s : k) :
      (B*determinantBinaryTraceChart (.inl (t,s))).trace=
        -B 0 0-B 0 1*t+s*(determinantBinarySlope B).eval t := by
    simp [determinantBinaryTraceChart,determinantBinarySlope,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have infinity (s : k) : (B*determinantBinaryTraceChart (.inr s)).trace= -B 1 1+s*(B 0 1) := by
    simp [determinantBinaryTraceChart,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [sub,←Equiv.sum_comp e,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ t : k,∑ s : k,ψ ((B*determinantBinaryTraceChart (.inl (t,s))).trace))+
    (∑ s : k,ψ ((B*determinantBinaryTraceChart (.inr s)).trace))=_
  simp_rw [finite,infinity,line,←Finset.mul_sum,mul_add]

omit [Fintype k] in
theorem determinantBinary_slopeNonzero (B : Mat k 2) (ns : ¬∃ c : k,B=c • 1) : determinantBinarySlope B≠0 := by
  intro eq
  have coeff (i : ℕ) := congrArg (fun p : Polynomial k ↦ p.coeff i) eq
  have a : B 1 0=0 := by simpa [determinantBinarySlope] using coeff 0
  have b : B 1 1=B 0 0 := by simpa [determinantBinarySlope,sub_eq_zero] using coeff 1
  have c : B 0 1=0 := by simpa [determinantBinarySlope] using coeff 2
  apply ns
  refine ⟨B 0 0,Matrix.ext fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [a,b,c]

theorem determinantBinary_traceBound (ψ : AddChar k ℂ) (nt : ψ≠1) (B : Mat k 2) :
    ‖determinantBinaryTraceSlice ψ B‖≤3*(Fintype.card k:ℝ)^(if ∃ c : k,B=c • 1 then 2 else 1 : ℕ) := by
  let q : ℝ := Fintype.card k
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  let P := determinantBinarySlope B
  let roots := Finset.univ.filter (fun t : k ↦ P.eval t=0)
  let term (t : k) := ψ (-B 0 0-B 0 1*t)
  have inner : ‖∑ t : k,if P.eval t=0 then term t else 0‖≤roots.card := by
    rw [←Finset.sum_filter]
    apply (norm_sum_le _ _).trans
    simp [term,AddChar.norm_apply,roots]
  have extra : ‖(if B 0 1=0 then ψ (-B 1 1) else 0)‖≤1 := by split_ifs <;> simp [AddChar.norm_apply]
  rw [determinantBinary_traceSpectrum ψ nt,norm_mul,Complex.norm_natCast]
  change q*‖(∑ t : k,if P.eval t=0 then term t else 0)+_‖≤_
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add inner extra)) (zero_le_one.trans oq)).trans
  by_cases scalar : ∃ c : k,B=c • 1
  · rw [ite_eq_left scalar]
    have le : (roots.card:ℝ)≤q := by dsimp only [q]; exact_mod_cast Finset.card_le_univ roots
    nlinarith [mul_nonneg (zero_le_one.trans oq) (sub_nonneg.mpr le),pow_le_pow_right₀ oq (show 1≤2 by decide)]
  · rw [ite_eq_right scalar,pow_one]
    have deg : P.natDegree≤2 := by dsimp [P,determinantBinarySlope]; compute_degree
    have cap : roots.card≤2 :=
      (Polynomial.card_le_degree_of_subset_roots (p:=P) (Z:=roots) (fun t ht ↦
        (Polynomial.mem_roots (determinantBinary_slopeNonzero B scalar)).mpr (Finset.mem_filter.mp ht).2)).trans deg
    have rcap : (roots.card:ℝ)≤2 := by exact_mod_cast cap
    nlinarith [mul_nonneg (zero_le_one.trans oq) (sub_nonneg.mpr rcap)]

end DimensionGrowth
