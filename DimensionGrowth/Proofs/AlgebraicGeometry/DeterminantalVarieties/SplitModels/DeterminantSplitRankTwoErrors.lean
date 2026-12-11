/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoIntersection
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoPencils
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankOnePairs
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Error bounds for all reciprocal equations with a rank-two argument.
The only geometric tests are one-sided vanishing and scalar compression. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

theorem determinantSplit_mixedPencilNorm (ψ : AddChar k ℂ) (nt : ψ≠1) (T A : Mat k 3) (rt : T.rank=2) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitMixedAt ψ T A‖≤q^8*((determinantSplitPencilFlags A T.adjugate:ℝ)+1) := by
  intro q
  let Q : ℂ := Fintype.card k
  let n := determinantSplitPencilFlags A T.adjugate
  have cast : (∑ s : k,if s=0 then (0:ℂ) else (determinantContainingFlags (A+s • T.adjugate).mulVecLin.range 2:ℂ))=
      (n:ℂ) := by simp only [n,determinantSplitPencilFlags,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have ns : ‖Q-1‖≤q := determinantSplit_cardSubOne k
  have last : ‖Q*(n:ℂ)-(Q-1)‖≤q*n+q := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,normQ,Complex.norm_natCast]
    gcongr
  rw [determinantSplit_mixedRankTwo ψ nt T A rt,cast]
  change ‖Q^6*(Q-1)*(Q*(n:ℂ)-(Q-1))‖≤_
  simp only [norm_mul,norm_pow,normQ]
  calc
    _ ≤ q^6*q*(q*n+q) := by gcongr
    _ = _ := by dsimp only [n]; ring

theorem determinantSplit_rankTwoErrorOfFlags (ψ : AddChar k ℂ) (nt : ψ≠1) (T A : Mat k 3) (rt : T.rank=2) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitError ψ A T‖≤2*q^12*((determinantSplitPencilFlags A T.adjugate:ℝ)+1)+
      3*q^(if ∃ c : k,T*A*T=c • T then 14 else 13 : ℕ) := by
  intro q
  apply (determinantSplit_errorBound ψ nt A T _ _ (determinantSplit_mixedPencilNorm ψ nt T A rt)
    (determinantSplit_mixedPencilNorm ψ⁻¹ (inv_ne_one.mpr nt) T A rt)
    (determinantSplit_rankTwoIntersectionNorm ψ nt T A rt)).trans
  dsimp only [q]; ring_nf; rfl

theorem determinantSplit_rankTwoError (ψ : AddChar k ℂ) (nt : ψ≠1) (T A : Mat k 3) (rt : T.rank=2)
    (ra : A.rank=2 ∨ IsUnit A.det) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitError ψ A T‖≤9*q^(if ∃ c : k,T*A*T=c • T then 14 else 13 : ℕ) := by
  intro q
  let n := determinantSplitPencilFlags A T.adjugate
  have jr := determinantSplit_adjugateRankTwo T rt
  have cap : n≤2*Fintype.card k := by
    rcases ra with rk|unit
    · exact determinantSplit_pencilThroughRankTwo A _ rk jr.le
    · exact (determinantSplit_pencilThroughUnit A _ unit jr.le).trans (by have := Fintype.card_pos (α:=k); omega)
  have rc : (n:ℝ)≤2*q := by dsimp only [q]; exact_mod_cast cap
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  apply (determinantSplit_rankTwoErrorOfFlags ψ nt T A rt).trans
  change 2*q^12*((n:ℝ)+1)+3*q^_≤9*q^_
  split_ifs <;> nlinarith [mul_nonneg (pow_nonneg (zero_le_one.trans oq) 12) (sub_nonneg.mpr rc),
    pow_le_pow_right₀ oq (show 12≤13 by decide),pow_le_pow_right₀ oq (show 13≤14 by decide)]

omit [Fintype k] in
theorem determinantSplit_rankOneCompression (T A : Mat k 3) (rt : T.rank=2) (ra : A.rank=1)
    (left : T*A≠0) (right : A*T≠0) : ¬∃ c : k,T*A*T=c • T := by
  rintro ⟨c,eq⟩
  by_cases cz : c=0
  · obtain ⟨_,u,v,_,entry⟩ := determinantRankOne_normalized A ra.le
    have ku : T *ᵥ u≠0 := fun z ↦ left (by rw [entry,mul_vecMulVec,z,zero_vecMulVec])
    have kv : v ᵥ* T≠0 := fun z ↦ right (by rw [entry,vecMulVec_mul,z,vecMulVec_zero])
    rw [cz,zero_smul,entry,mul_vecMulVec,vecMulVec_mul,vecMulVec_eq_zero] at eq
    exact (eq.resolve_left ku |> kv)
  · have small := (rank_mul_le_left (T*A) T).trans (rank_mul_le_right T A)
    rw [eq,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero cz)] at small
    omega

theorem determinantSplit_rankTwoLowError (ψ : AddChar k ℂ) (nt : ψ≠1) (T A : Mat k 3) (rt : T.rank=2) (ra : A.rank=1) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitError ψ A T‖≤11*q^(if T*A=0 ∨ A*T=0 then 14 else 13 : ℕ) := by
  intro q
  let n := determinantSplitPencilFlags A T.adjugate
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have mono (i j : ℕ) (le : i≤j) : q^i≤q^j := pow_le_pow_right₀ oq le
  apply (determinantSplit_rankTwoErrorOfFlags ψ nt T A rt).trans
  change 2*q^12*((n:ℝ)+1)+3*q^_≤11*q^_
  by_cases zero : T*A=0 ∨ A*T=0
  · rw [ite_eq_left zero]
    have cap : (n:ℝ)≤3*q^2 := by
      dsimp only [q]; exact_mod_cast determinantSplit_pencilThroughRankOne A T.adjugate (determinantSplit_adjugateRankTwo T rt)
    split_ifs <;> nlinarith [mono 12 14 (by decide),mono 13 14 (by decide),
      mul_nonneg (pow_nonneg (zero_le_one.trans oq) 12) (sub_nonneg.mpr cap)]
  · rw [ite_eq_right zero,ite_eq_right (determinantSplit_rankOneCompression T A rt ra (mt Or.inl zero) (mt Or.inr zero))]
    have cap : (n:ℝ)≤q := by dsimp only [q]; exact_mod_cast determinantSplit_pencilTransverse T A rt ra (mt Or.inl zero) (mt Or.inr zero)
    nlinarith [mono 12 13 (by decide),pow_nonneg (zero_le_one.trans oq) 13,
      mul_nonneg (pow_nonneg (zero_le_one.trans oq) 12) (sub_nonneg.mpr cap)]

theorem determinantSplit_lowRankTwoError (ψ : AddChar k ℂ) (nt : ψ≠1) (T A : Mat k 3) (rt : T.rank=2) (ra : A.rank=1) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitError ψ T A‖≤9*q^(if T*A=0 ∨ A*T=0 then 15 else 13 : ℕ) := by
  intro q
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have mono (i j : ℕ) (le : i≤j) : q^i≤q^j := pow_le_pow_right₀ oq le
  have pc : determinantContainingFlags T.mulVecLin.range 2=1 := by
    simp [determinantContainingFlags_planes,finrank_range_mulVecLin,rt]
  have mixed (χ : AddChar k ℂ) (nz : χ≠1) : ‖determinantSplitMixedAt χ A T‖≤2*q^9 := by
    have b := determinantSplit_mixedRankOneNorm χ nz A T ra
    dsimp only at b
    rw [pc,Nat.cast_one,one_mul] at b
    change ‖_‖≤q^8*(q+1) at b
    nlinarith [mono 8 9 (by decide)]
  obtain ⟨j,u,v,uj,eq⟩ := determinantRankOne_normalized A ra.le
  have nu : u≠0 := fun z ↦ by simp [z] at uj
  have nv : v≠0 := fun z ↦ by simp [eq,z] at ra
  have joint := determinantSplit_rankOneIntersectionNorm ψ nt T u v nu nv
  rw [←eq] at joint
  have err := determinantSplit_errorBound ψ nt T A _ _ (mixed ψ nt) (mixed ψ⁻¹ (inv_ne_one.mpr nt)) joint
  apply err.trans
  change 2*q^4*(2*q^9)+(q^12*((if _ then q^3 else 0)+(if _ then q^3 else 0)+q)+2*q^13)≤9*q^_
  by_cases zero : T*A=0 ∨ A*T=0
  · rw [ite_eq_left zero]
    split_ifs <;> nlinarith [mono 13 15 (by decide),pow_nonneg (zero_le_one.trans oq) 15]
  · have left : T *ᵥ u≠0 := fun z ↦ zero (Or.inl (by rw [eq,mul_vecMulVec,z,zero_vecMulVec]))
    have right : Tᵀ *ᵥ v≠0 := fun z ↦ zero (Or.inr (by rw [eq,vecMulVec_mul,←mulVec_transpose,z,vecMulVec_zero]))
    rw [ite_eq_right zero,ite_eq_right left,ite_eq_right right]
    nlinarith [pow_nonneg (zero_le_one.trans oq) 13]

theorem determinantReciprocal_transfer (k : Type) [Field k] [Fintype k] (x y : ℂ) (b d : ℝ)
    (swap : ‖y‖≤(Fintype.card k:ℝ)*b)
    (err : ‖(Fintype.card k:ℂ)^9*x-(Fintype.card k:ℂ)^8*y‖≤(Fintype.card k:ℝ)^9*d) :
    ‖x‖≤b+d := by
  let q : ℝ := Fintype.card k
  let Q : ℂ := Fintype.card k
  have qp : 0<q := by dsimp only [q]; positivity
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have eq : Q^9*x=(Q^9*x-Q^8*y)+Q^8*y := by ring
  have le := norm_add_le (Q^9*x-Q^8*y) (Q^8*y)
  rw [←eq] at le
  simp only [norm_mul,norm_pow,normQ] at le
  apply le_of_mul_le_mul_left _ (pow_pos qp 9)
  calc
    _ ≤ q^9*d+q^8*(q*b) := le.trans (add_le_add err (mul_le_mul_of_nonneg_left swap (pow_nonneg qp.le 8)))
    _ = _ := by ring

theorem determinantSplit_transferBound (ψ : AddChar k ℂ) (H A : Mat k 3) (b d : ℝ)
    (swap : ‖determinantSplitPair ψ A H‖≤(Fintype.card k:ℝ)*b)
    (err : ‖determinantSplitError ψ H A‖≤(Fintype.card k:ℝ)^9*d) :
    ‖determinantSplitPair ψ H A‖≤b+d :=
  determinantReciprocal_transfer k _ _ b d swap err

end DimensionGrowth
