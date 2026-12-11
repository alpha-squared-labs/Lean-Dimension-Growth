/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalFibres
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreGauss
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! Fixed-pair tangential Gauss summation on the four-normal model.
The normal mask may remove prescribed factors at either endpoint. -/

public noncomputable section
open Module Matrix Finset
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

@[expose] def block (M : Mat k N) (B : Vec k 4 →ₗ[k] Vec k N) (C : Vec k 4 → k)
    (x : Vec k N) (t : Vec k 4) : k := t 0*quad M x+t 0*dot x (B t)+C t

private theorem tangent (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (M : Mat k N) (sym : M.IsSymm) (B : Vec k 4 →ₗ[k] Vec k N) (C : Vec k 4 → k)
    (d v : Vec k N) (p t : Vec k 4) (b r l : k) (reg : coeff p t b r≠0) :
    ‖∑ x : Vec k N,ψ (b*block M B C x t+r*block M B C (x+d) (t+p)+dot v x+l)‖ ≤
      if v+B (normalValue p t b r)∈M.mulVecLin.range then residueSize k^((N:ℝ)-M.rank/2) else 0 := by
  classical
  let a := coeff p t b r
  let w := v+B (normalValue p t b r)+(2*r*(t+p) 0) • (M*ᵥ d)
  let c := b*block M B C 0 t+r*block M B C d (t+p)+l
  have tr := DimensionGrowth.translate M sym (c:=1)
  have shift (x : Vec k N) : quad M (x+d)=quad M x+2*dot (M*ᵥd) x+quad M d := by simpa using tr x d
  have form (x : Vec k N) :
      b*block M B C x t+r*block M B C (x+d) (t+p)+dot v x+l=quad (a • M) x+dot w x+c := by
    have dotEq (u z : Vec k N) : dot u z=u ⬝ᵥ z := rfl
    dsimp only [c,block]
    rw [shift,show quad (a • M) x=a*quad M x from by
      change x ⬝ᵥ (a • M)*ᵥx=a*(x ⬝ᵥ M*ᵥx);rw [smul_mulVec,dotProduct_smul,smul_eq_mul]]
    simp only [a,w,normalValue,coeff,dotEq,map_add,map_smul,
      smul_dotProduct,add_dotProduct,smul_eq_mul,zero_dotProduct,show quad M 0=0 from zero_dotProduct _,dotProduct_add,
      dotProduct_comm x (B t),dotProduct_comm x (B p)]
    ring
  let T := phaseSum ψ Set.univ (fun x ↦ quad (a • M) x+dot w x)
  have factor : (∑ x : Vec k N,ψ (b*block M B C x t+r*block M B C (x+d) (t+p)+dot v x+l))=T*ψ c := by
    simp only [T,phaseSum,Set.mem_univ,ite_true,form,AddChar.map_add_eq_mul,Finset.sum_mul]
  have ker (x : Vec k N) : (a • M)*ᵥx=0 ↔ M*ᵥx=0 := by rw [smul_mulVec,smul_eq_zero];simp [a,reg]
  have rank : (a • M).rank=M.rank := Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero reg)
  have member : w∈M.mulVecLin.range ↔ v+B (normalValue p t b r)∈M.mulVecLin.range :=
    Submodule.add_mem_iff_left _ (M.mulVecLin.range.smul_mem _ (LinearMap.mem_range_self M.mulVecLin d))
  have gauss := quadratic_rank_radical ψ nt odd (a • M) (sym.smul a) w
  have image := endpointQuadratic_compatibility_iff M sym w
  rw [factor,norm_mul,AddChar.norm_apply,mul_one]
  split_ifs with good
  · exact (gauss.1 (fun x hx ↦ image.mpr (member.mpr good) x ((ker x).mp hx))).le.trans_eq (by rw [rank])
  · have fails := mt image.mp (mt member.mp good)
    push Not at fails
    obtain ⟨x,hx,bad⟩ := fails
    rw [show T=0 from gauss.2 ⟨x,(ker x).mpr hx,bad⟩,norm_zero]

theorem regular_pair_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (M : Mat k N) (sym : M.IsSymm) (B : Vec k 4 →ₗ[k] Vec k N)
    (onto : Function.Surjective (M.mulVecLin.range.mkQ.comp B)) (C : Vec k 4 → k)
    (d v : Vec k N) (p : Vec k 4) (l : Vec k 4 → k) (b r : k) (den : b+r≠0)
    (O : Set (Vec k 4)) :
    ‖∑ t : Vec k 4,if t∈O ∧ coeff p t b r≠0 then
      ∑ x : Vec k N,ψ (b*block M B C x t+r*block M B C (x+d) (t+p)+dot v x+l t) else 0‖ ≤
      2*residueSize k^((4:ℝ)+M.rank/2) := by
  let q := residueSize k
  let K := q^((N:ℝ)-M.rank/2)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let S := univ.filter fun t ↦ coeff p t b r≠0 ∧ v+B (normalValue p t b r)∈M.mulVecLin.range
  have sizes := compatible_card odd M B onto p v b r den
  have cap : (S.card:ℝ) ≤ 2*q^(4-(N-M.rank)) := by
    change (S.card:ℝ)≤2*(Fintype.card k:ℝ)^(4-(N-M.rank));exact_mod_cast sizes
  have rk := (M.mulVecLin.range.mkQ.comp B).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun] at rk
  have dim := M.mulVecLin.range.finrank_quotient_add_finrank
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at dim
  have expo : ((4-(N-M.rank):ℕ):ℝ)+((N:ℝ)-M.rank/2)=4+M.rank/2 := by
    have rkN : M.rank≤N := by omega
    have small : N-M.rank≤4 := by omega
    rw [Nat.cast_sub small,Nat.cast_sub rkN];push_cast;ring
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ t : Vec k 4,if t∈S then K else 0 := by
      apply sum_le_sum
      intro t _
      by_cases good : t∈O ∧ coeff p t b r≠0
      · rw [ite_eq_left good]
        simpa [S,good.2,K,q] using tangent ψ nt odd M sym B C d v p t b r (l t) good.2
      · rw [ite_eq_right good,norm_zero];split_ifs <;> positivity
    _ = (S.card:ℝ)*K := by simp
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right cap (Real.rpow_nonneg qp.le _)).trans
      rw [mul_assoc,←Real.rpow_natCast,←Real.rpow_add qp,expo]

end DimensionGrowth.QuadricFourNormal
