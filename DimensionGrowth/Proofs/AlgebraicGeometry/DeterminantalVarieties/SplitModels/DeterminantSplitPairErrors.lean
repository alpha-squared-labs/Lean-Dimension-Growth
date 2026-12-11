/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRulingSum

/-! Norm estimates for the reciprocal equation. Two equations with
interchanged shift and frequency suffice because their main terms
are smaller by a factor equal to the field cardinality. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

def determinantSplitError (ψ : AddChar k ℂ) (H A : Mat k 3) : ℂ :=
  let q : ℂ := Fintype.card k
  q^9*determinantSplitPair ψ H A-q^8*determinantSplitPair ψ A H

theorem determinantSplit_errorBound (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3) (d i : ℝ)
    (d₁ : ‖determinantSplitMixedAt ψ A H‖≤d) (d₂ : ‖determinantSplitMixedAt ψ⁻¹ A H‖≤d)
    (joint : ‖determinantSplitIntersection ψ A H‖ ≤ i) :
    ‖determinantSplitError ψ H A‖≤2*(Fintype.card k:ℝ)^4*d+i := by
  let Q : ℂ := Fintype.card k
  let D := determinantSplitMixedAt ψ A H+ψ (-(H*A).trace)*determinantSplitMixedAt ψ⁻¹ A H
  let I := determinantSplitIntersection ψ A H
  have err : determinantSplitError ψ H A=I-Q^4*D := by
    change (Fintype.card k:ℂ)^9*determinantSplitPair ψ H A-(Fintype.card k:ℂ)^8*determinantSplitPair ψ A H=_
    rw [determinantSplit_pairExpansion ψ nt H A]
    dsimp only [I,Q,D]
    ring
  have sum : ‖D‖≤d+d := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,AddChar.norm_apply,one_mul]
    exact add_le_add d₁ d₂
  rw [err]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_pow,show ‖Q‖=(Fintype.card k:ℝ) from Complex.norm_natCast _]
  calc
    _ ≤ i+(Fintype.card k:ℝ)^4*(d+d) := by gcongr
    _ = _ := by ring

/-- Reciprocal inequalities with main coefficient q⁸ and normalization q⁹. -/
theorem determinantReciprocal_normBound (k : Type) [Field k] [Fintype k] (x y : ℂ) (B : ℝ) (nb : 0≤B)
    (first : ‖(Fintype.card k:ℂ)^9*x-(Fintype.card k:ℂ)^8*y‖≤(Fintype.card k:ℝ)^9*B)
    (second : ‖(Fintype.card k:ℂ)^9*y-(Fintype.card k:ℂ)^8*x‖≤(Fintype.card k:ℝ)^9*B) :
    ‖x‖≤2*B ∧ ‖y‖≤2*B := by
  let q : ℝ := Fintype.card k
  let Q : ℂ := Fintype.card k
  have two : 2≤q := by dsimp only [q]; exact_mod_cast (show 2≤Fintype.card k from Fintype.one_lt_card)
  have qp : 0<q := by linarith
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have step (x y : ℂ) (err : ‖Q^9*x-Q^8*y‖≤q^9*B) : q*‖x‖≤‖y‖+q*B := by
    have n : ‖Q^9*x‖≤q^9*B+‖Q^8*y‖ := by
      calc
        _ = ‖(Q^9*x-Q^8*y)+Q^8*y‖ := by rw [sub_add_cancel]
        _ ≤ ‖Q^9*x-Q^8*y‖+‖Q^8*y‖ := norm_add_le _ _
        _ ≤ _ := by gcongr
    simp only [norm_mul,norm_pow,normQ] at n
    apply le_of_mul_le_mul_left _ (pow_pos qp 8)
    nlinarith only [n]
  have solve (x y : ℝ) (h : q*x≤y+q*B) (order : y≤x) : x≤2*B := by
    apply le_of_mul_le_mul_left _ (by linarith : 0<q-1)
    nlinarith [mul_nonneg (sub_nonneg.mpr two) nb]
  have f := step _ _ first
  have s := step _ _ second
  rcases le_total ‖x‖ ‖y‖ with ord|ord
  · exact ⟨ord.trans (solve _ _ s ord),solve _ _ s ord⟩
  · exact ⟨solve _ _ f ord,ord.trans (solve _ _ f ord)⟩

theorem determinantSplit_mutualBound (ψ : AddChar k ℂ) (H A : Mat k 3) (B : ℝ) (nb : 0≤B)
    (first : ‖determinantSplitError ψ H A‖≤(Fintype.card k:ℝ)^9*B)
    (second : ‖determinantSplitError ψ A H‖≤(Fintype.card k:ℝ)^9*B) :
    ‖determinantSplitPair ψ H A‖≤2*B ∧ ‖determinantSplitPair ψ A H‖≤2*B :=
  determinantReciprocal_normBound k _ _ B nb first second

theorem determinantSplit_cardSubOne (k : Type) [Field k] [Fintype k] :
    ‖(Fintype.card k:ℂ)-1‖≤(Fintype.card k:ℝ) := by
  have one : 1≤(Fintype.card k:ℝ) := by exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  rw [show (Fintype.card k:ℂ)-1=(((Fintype.card k:ℝ)-1:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr one)]
  linarith

theorem determinantSplit_mixedRankOneNorm (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3) (rank : H.rank=1) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitMixedAt ψ H A‖≤q^8*((determinantContainingFlags A.mulVecLin.range 2:ℝ)*q+1) := by
  intro q
  rw [determinantSplit_mixedRankOneValue ψ nt H A rank]
  let n := determinantContainingFlags A.mulVecLin.range 2
  have last : ‖(n:ℂ)*(Fintype.card k:ℂ)-1‖≤(n:ℝ)*q+1 := by
    apply (norm_sub_le _ _).trans
    simp [q]
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  change q^6*‖(Fintype.card k:ℂ)-1‖^2*‖(n:ℂ)*(Fintype.card k:ℂ)-1‖≤_
  calc
    _ ≤ q^6*q^2*((n:ℝ)*q+1) := by
      have h := determinantSplit_cardSubOne k
      gcongr
    _ = _ := by dsimp only [n]; ring

theorem determinantSplit_rankOneIntersectionNorm (ψ : AddChar k ℂ) (nt : ψ≠1) (A : Mat k 3)
    (u v : Vec k 3) (nu : u≠0) (nv : v≠0) :
    let H := vecMulVec u v
    let q : ℝ := Fintype.card k
    ‖determinantSplitIntersection ψ H A‖≤q^12*
      ((if A *ᵥ u=0 then q^3 else 0)+(if Aᵀ *ᵥ v=0 then q^3 else 0)+q)+2*q^13 := by
  intro H q
  let Q : ℂ := Fintype.card k
  let a := Q^6-Q^5
  let b := Q^7-Q^6
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have am : ‖a‖≤q^6 := by
    rw [show a=Q^5*(Q-1) by dsimp [a]; ring,norm_mul,norm_pow,normQ]
    calc
      _ ≤ q^5*q := mul_le_mul_of_nonneg_left (determinantSplit_cardSubOne k) (by dsimp only [q]; positivity)
      _ = _ := by ring
  have bm : ‖b‖≤q^7 := by
    rw [show b=Q^6*(Q-1) by dsimp [b]; ring,norm_mul,norm_pow,normQ]
    calc
      _ ≤ q^6*q := mul_le_mul_of_nonneg_left (determinantSplit_cardSubOne k) (by dsimp only [q]; positivity)
      _ = _ := by ring
  let c : ℂ := if A *ᵥ u=0 then Q^3 else 0
  let r : ℂ := if Aᵀ *ᵥ v=0 then Q^3 else 0
  let l : ℂ := if (A*H).trace=0 then Q else 0
  have cs : ‖c‖=(if A *ᵥ u=0 then q^3 else 0) := by dsimp only [c]; split_ifs <;> simp [normQ]
  have rs : ‖r‖=(if Aᵀ *ᵥ v=0 then q^3 else 0) := by dsimp only [r]; split_ifs <;> simp [normQ]
  have ls : ‖l‖≤q := by dsimp only [l]; split_ifs <;> simp [normQ,q]
  have line : ‖c+r-l‖≤‖c‖+‖r‖+q :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ls)
  have phase : ‖(1:ℂ)+ψ (-(A*H).trace)‖≤2 := (norm_add_le _ _).trans (by rw [norm_one,AddChar.norm_apply]; norm_num)
  rw [determinantSplit_rankOneIntersection ψ nt A u v nu nv]
  change ‖a^2*(c+r-l)+a*b*(1+ψ (-(A*H).trace))‖≤_
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_pow]
  calc
    _ ≤ (q^6)^2*(‖c‖+‖r‖+q)+q^6*q^7*2 := by gcongr
    _ = _ := by rw [cs,rs]; ring

end DimensionGrowth
