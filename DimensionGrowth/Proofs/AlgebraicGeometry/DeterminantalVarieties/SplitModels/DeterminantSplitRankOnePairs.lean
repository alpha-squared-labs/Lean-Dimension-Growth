/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitPairErrors
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! At two rank-one arguments the reciprocal error is at most a
constant times q^15. At one rank-one argument and one invertible
argument both errors are at most a constant times q^13. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem rankOne_planes (T : Mat k 3) (rk : T.rank=1) :
    determinantContainingFlags T.mulVecLin.range 2=Fintype.card k+1 := by
  simp [determinantContainingFlags_planes,finrank_range_mulVecLin,rk,Finset.sum_range_succ,Nat.add_comm]

omit [Fintype k] in
theorem determinantRankOne_nonzeroTensor (T : Mat k 3) (rk : T.rank=1) :
    ∃ u v : Vec k 3,u≠0 ∧ v≠0 ∧ T=vecMulVec u v := by
  obtain ⟨j,u,v,uj,eq⟩ := determinantRankOne_normalized T rk.le
  have nz : T≠0 := fun z ↦ by simp [z] at rk
  exact ⟨u,v,fun z ↦ by simp [z] at uj,fun z ↦ nz (by simp [eq,z]),eq⟩

omit [Fintype k] in
theorem determinantSplit_singularNonscalar (T : Mat k 3) (pos : 0<T.rank) (low : T.rank<3) :
    ¬∃ c : k,T=c • 1 := by
  rintro ⟨c,rfl⟩
  have det := (determinantSplit_singularRank _).mpr low
  have cz : c=0 := by
    by_contra nc
    exact (pow_ne_zero 3 nc) (by simpa only [det_smul,Fintype.card_fin,det_one,mul_one] using det)
  simp [cz] at pos

theorem determinantSplit_mixedIdentityNonscalar (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) (ns : ¬∃ c : k,T=c • 1) :
    ‖determinantSplitMixedAt ψ 1 T‖≤9*(Fintype.card k:ℝ)^9 := by
  let q : ℝ := Fintype.card k
  let Q : ℂ := Fintype.card k
  let a := Q^6-Q^5
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have qp := zero_le_one.trans oq
  have normQ : ‖Q‖=q := Complex.norm_natCast _
  have sub : ‖Q-1‖≤q := determinantSplit_cardSubOne k
  have am : ‖a‖≤q^6 := by
    rw [show a=Q^5*(Q-1) by dsimp [a]; ring,norm_mul,norm_pow,normQ]
    calc
      _ ≤ q^5*q := mul_le_mul_of_nonneg_left sub (pow_nonneg qp 5)
      _ = _ := by ring
  let n := determinantContainingFlags T.mulVecLin.range 2
  have pc : n≤Fintype.card k+1 := by
    simpa only [zero_smul,sub_zero,n] using determinantSplit_eigenFlags_nonscalar T ns 0
  have pc' : (n:ℝ)≤q+1 := by dsimp only [q]; exact_mod_cast pc
  have slice := determinantSplit_rankOneSliceBound ψ nt T _ (determinantSplit_eigenFlags_nonscalar T ns)
  push_cast at slice
  change ‖determinantSplitRankOneSlice ψ T‖≤3*q^2*(q+1) at slice
  rw [determinantSplit_mixedAllSlices ψ nt T]
  change ‖(a*determinantSplitRankOneSlice ψ T+Q^6*(Q-1))-Q^2*a*(n:ℂ)‖≤_
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul,norm_pow,normQ]
  rw [Complex.norm_natCast n]
  change _≤9*q^9
  calc
    _ ≤ q^6*(3*q^2*(q+1))+q^6*q+q^2*q^6*(q+1) := by gcongr
    _ ≤ _ := by nlinarith [pow_le_pow_right₀ oq (show 8≤9 by decide),pow_le_pow_right₀ oq (show 7≤9 by decide)]

theorem determinantSplit_mixedIdentityRankOne (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) (rk : T.rank=1) :
    ‖determinantSplitMixedAt ψ 1 T‖≤9*(Fintype.card k:ℝ)^9 :=
  determinantSplit_mixedIdentityNonscalar ψ nt T (determinantSplit_singularNonscalar _ (by omega) (by omega))

theorem determinantSplit_rankOneError (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3)
    (hr : H.rank=1) (ar : A.rank=1) :
    ‖determinantSplitError ψ H A‖≤11*(Fintype.card k:ℝ)^15 := by
  let q : ℝ := Fintype.card k
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have mono (i j : ℕ) (le : i≤j) : q^i≤q^j := pow_le_pow_right₀ oq le
  have mixed (χ : AddChar k ℂ) (nz : χ≠1) : ‖determinantSplitMixedAt χ A H‖≤3*q^10 := by
    have b := determinantSplit_mixedRankOneNorm χ nz A H ar
    rw [rankOne_planes H hr] at b
    push_cast at b
    change ‖_‖≤q^8*((q+1)*q+1) at b
    nlinarith [mono 8 10 (by decide),mono 9 10 (by decide)]
  obtain ⟨u,v,nu,nv,eq⟩ := determinantRankOne_nonzeroTensor A ar
  have joint : ‖determinantSplitIntersection ψ A H‖≤5*q^15 := by
    rw [eq]
    apply (determinantSplit_rankOneIntersectionNorm ψ nt H u v nu nv).trans
    change q^12*((if _ then q^3 else 0)+(if _ then q^3 else 0)+q)+2*q^13≤5*q^15
    split_ifs <;> nlinarith [mono 13 15 (by decide),pow_nonneg (zero_le_one.trans oq) 15]
  have err := determinantSplit_errorBound ψ nt H A _ _ (mixed ψ nt) (mixed ψ⁻¹ (inv_ne_one.mpr nt)) joint
  change ‖_‖≤2*q^4*(3*q^10)+5*q^15 at err
  change ‖_‖≤11*q^15
  nlinarith [mono 14 15 (by decide)]

theorem determinantSplit_rankOnePairBound (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3)
    (hr : H.rank=1) (ar : A.rank=1) :
    ‖determinantSplitPair ψ H A‖≤22*(Fintype.card k:ℝ)^6 := by
  let q : ℝ := Fintype.card k
  have step (X Y : Mat k 3) (rx : X.rank=1) (ry : Y.rank=1) :
      ‖determinantSplitError ψ X Y‖≤q^9*(11*q^6) := by
    convert determinantSplit_rankOneError ψ nt X Y rx ry using 1
    dsimp only [q]
    ring
  have b := (determinantSplit_mutualBound ψ H A (11*q^6) (by dsimp only [q]; positivity)
    (step H A hr ar) (step A H ar hr)).1
  linarith

/-- Uniform in the eigenvalue and in whether the rank-one matrix is nilpotent. -/
theorem determinantSplit_unitRankOneBounds (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) (rk : T.rank=1) :
    let q : ℝ := Fintype.card k
    ‖determinantSplitPair ψ 1 T‖≤36*q^4 ∧ ‖determinantSplitPair ψ T 1‖≤36*q^4 := by
  intro q
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have mixed (χ : AddChar k ℂ) (nz : χ≠1) : ‖determinantSplitMixedAt χ T 1‖≤q^8 := by
    simpa only [determinantContainingFlags_planes,finrank_range_mulVecLin,Matrix.rank_one,Fintype.card_fin,
      Nat.sub_self,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul,zero_add,mul_one,q] using
      determinantSplit_mixedRankOneNorm χ nz T 1 rk
  obtain ⟨u,v,nu,nv,eq⟩ := determinantRankOne_nonzeroTensor T rk
  have joint : ‖determinantSplitIntersection ψ T 1‖≤3*q^13 := by
    rw [eq]
    have b := determinantSplit_rankOneIntersectionNorm ψ nt 1 u v nu nv
    simp only [one_mulVec,transpose_one,nu,nv,ite_false,add_zero,zero_add] at b
    convert b using 1
    dsimp only [q]
    ring
  have first := determinantSplit_errorBound ψ nt 1 T _ _ (mixed ψ nt) (mixed ψ⁻¹ (inv_ne_one.mpr nt)) joint
  have zero : determinantSplitIntersection ψ (1:Mat k 3) T=0 := by simp [determinantSplitIntersection,determinantSplit_correctionsDisjoint]
  have second := determinantSplit_errorBound ψ nt T 1 _ 0 (determinantSplit_mixedIdentityRankOne ψ nt T rk)
    (determinantSplit_mixedIdentityRankOne ψ⁻¹ (inv_ne_one.mpr nt) T rk) (by rw [zero,norm_zero])
  change ‖_‖≤2*q^4*q^8+3*q^13 at first
  change ‖_‖≤2*q^4*(9*q^9)+0 at second
  have b := determinantSplit_mutualBound ψ 1 T (18*q^4) (by dsimp only [q]; positivity)
    (by change ‖_‖≤q^9*(18*q^4); nlinarith [pow_le_pow_right₀ oq (show 12≤13 by decide),pow_nonneg (zero_le_one.trans oq) 13])
    (by change ‖_‖≤q^9*(18*q^4); nlinarith)
  constructor <;> linarith [b.1,b.2]

end DimensionGrowth
