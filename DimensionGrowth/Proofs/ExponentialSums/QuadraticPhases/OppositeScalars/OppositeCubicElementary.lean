/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeQuadraticEvaluation
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums

/-! For the base-free eightfold, the Salié bound at rank one and the
trivial scalar bound at every higher rank suffice. These estimates hold
also when either scalar phase coefficient vanishes. -/

public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

private theorem oppositeQuadratic_elementary (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (A : Mat k n) (sym : A.IsSymm) (a : k) (u : Vec k n) :
    ‖oppositeQuadraticPiece ψ A a (A *ᵥ u)‖ ≤
      2*(residueSize k)^((n:ℝ)-A.rank/2-(if A.rank=1 then 3/2 else 1)) := by
  classical
  let q := residueSize k
  let d := -quad A u/4
  let S := ∑ r : k, if r=0 then (0:ℂ) else (quadraticChar k r:ℂ)^A.rank * ψ (a*r+d/r)
  have qp : 0<q := by dsimp [q,residueSize]; positivity
  have eq : ‖oppositeQuadraticPiece ψ A a (A *ᵥ u)‖=q^((n:ℝ)-A.rank/2-2)*‖S‖ :=
    oppositeQuadratic_normFormula ψ nt odd A sym a u
  rw [eq]
  by_cases rank : A.rank=1
  · have twist : S=salieSum ψ a d := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases z : r=0 <;> simp [z,rank]
    rw [ite_eq_left rank,twist]
    calc
      _ ≤ q^((n:ℝ)-A.rank/2-2)*(2*Real.sqrt q) := mul_le_mul_of_nonneg_left (salieSum_bound ψ nt odd a d) (Real.rpow_nonneg qp.le _)
      _ = _ := by
        change _=2*q^((n:ℝ)-A.rank/2-3/2)
        rw [Real.sqrt_eq_rpow,show (n:ℝ)-A.rank/2-3/2=((n:ℝ)-A.rank/2-2)+1/2 by ring,Real.rpow_add qp]
        ring
  · have scalar : ‖S‖≤q := calc
      _ ≤ ∑ r : k, ‖if r=0 then (0:ℂ) else (quadraticChar k r:ℂ)^A.rank * ψ (a*r+d/r)‖ := norm_sum_le ..
      _ ≤ ∑ _r : k, (1:ℝ) := Finset.sum_le_sum fun r _ ↦ by
        by_cases z : r=0
        · simp [z]
        rw [ite_eq_right z,norm_mul,AddChar.norm_apply,mul_one,norm_pow]
        have small : ‖(quadraticChar k r:ℂ)‖ ≤ 1 := by
          rcases quadraticChar_isQuadratic k r with h | h | h <;> rw [h] <;> norm_num
        exact pow_le_one₀ (norm_nonneg _) small
      _ = q := by simp [q,residueSize]
    rw [ite_eq_right rank]
    calc
      _ ≤ q^((n:ℝ)-A.rank/2-2)*q := mul_le_mul_of_nonneg_left scalar (Real.rpow_nonneg qp.le _)
      _ = q^((n:ℝ)-A.rank/2-1) := by rw [←Real.rpow_add_one qp.ne']; congr 1; ring
      _ ≤ _ := by change _≤2*q^((n:ℝ)-A.rank/2-1); linarith [Real.rpow_nonneg qp.le ((n:ℝ)-A.rank/2-1)]

/-- An elementary opposite-scalar estimate in the original displacement
and frequency coordinates, including the vanishing off the row space. -/
theorem oppositeCubic_elementaryBounds [NeZero (2:k)] [NeZero (3:k)]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k n} (hom : F.IsHomogeneous 3) (h l : Vec k n) :
    let H := hessian F h
    let T := scalarPiece ψ F Set.univ (fun _ _ b r ↦ r≠0 ∧ b= -r) h l
    (l∉H.mulVecLin.range → T=0) ∧
      ‖T‖ ≤ 2*(residueSize k)^((n:ℝ)-H.rank/2-(if H.rank=1 then 3/2 else 1)) := by
  classical
  intro H T
  let A := (2:k)⁻¹ • H
  let a := eval h F/4
  have sym : A.IsSymm := (hessian_isSymm F h).smul _
  have eq := scalarPiece_opposite_midpoint ψ hom h l
  change T=ψ (-dot l ((2:k)⁻¹ • h))*oppositeQuadraticPiece ψ A a l at eq
  have two := NeZero.ne (2:k)
  have rank : A.rank=H.rank := Matrix.rank_smul_of_mem_nonZeroDivisors H (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero two))
  have points (x : Vec k n) : A *ᵥ x=H *ᵥ ((2:k)⁻¹ • x) := by rw [mulVec_smul,show A=_ from rfl,smul_mulVec]
  have van (off : l∉H.mulVecLin.range) : T=0 := by
    rw [eq,oppositeQuadratic_offImage ψ nt odd A sym a l (fun ⟨x,hx⟩ ↦ off ⟨(2:k)⁻¹ • x,(points x).symm.trans hx⟩),mul_zero]
  refine ⟨van,?_⟩
  by_cases compatible : l∈H.mulVecLin.range
  · obtain ⟨u,hu⟩ := compatible
    have proj : A *ᵥ ((2:k) • u)=l := by rw [points,smul_smul,inv_mul_cancel₀ two,one_smul]; exact hu
    rw [eq,norm_mul,AddChar.norm_apply,one_mul,←proj,←rank]
    exact oppositeQuadratic_elementary ψ nt odd A sym a _
  · rw [van compatible,norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end DimensionGrowth
