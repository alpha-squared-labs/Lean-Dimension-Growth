/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeQuadraticEvaluation

/-! Pointwise bounds on the unmasked opposite term of the original
cubic. Both the displacement and the covector are in the original
residue coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem oppositeCubic_originalBounds (gauss : Claim.quadraticAndScalarSums) {k : Type} [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] {n : ℕ} (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k n} (hom : F.IsHomogeneous 3) (h l : Vec k n) :
    let H := hessian F h
    let q := residueSize k
    let T := scalarPiece ψ F Set.univ (fun _ _ b r ↦ r≠0 ∧ b=-r) h l
    (l∉H.mulVecLin.range → T=0) ∧ ∀ u, H *ᵥ u=l →
      (eval h F≠0 ∨ quad H u≠0 ∨ Odd H.rank → ‖T‖ ≤ 2*q^((n:ℝ)-H.rank/2-3/2)) ∧
      (eval h F=0 → quad H u=0 → Even H.rank → ‖T‖=q^((n:ℝ)-H.rank/2-2)*(q-1)) := by
  classical
  intro H q T
  let A := (2:k)⁻¹ • H
  let a := eval h F/4
  have sym : A.IsSymm := (hessian_isSymm F h).smul _
  have eq := scalarPiece_opposite_midpoint ψ hom h l
  change T=ψ (-dot l ((2:k)⁻¹ • h))*oppositeQuadraticPiece ψ A a l at eq
  have two := NeZero.ne (2:k)
  have four : (4:k)≠0 := by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero two two
  have rank : A.rank=H.rank := Matrix.rank_smul_of_mem_nonZeroDivisors H (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero two))
  have points (x : Vec k n) : A *ᵥ x=H *ᵥ ((2:k)⁻¹ • x) := by rw [mulVec_smul,show A=_ from rfl,smul_mulVec]
  constructor
  · intro off
    rw [eq,oppositeQuadratic_offImage ψ nontriv odd A sym a l (fun ⟨x,hx⟩ ↦ off ⟨(2:k)⁻¹ • x,(points x).symm.trans hx⟩),mul_zero]
  intro u pre
  have proj : A *ᵥ ((2:k) • u)=l := by rw [points,smul_smul,inv_mul_cancel₀ two,one_smul,pre]
  have dual : quad A ((2:k) • u)=2*quad H u := by
    change ((2:k) • u) ⬝ᵥ A *ᵥ ((2:k) • u)=_
    rw [proj,←pre,smul_dotProduct]; rfl
  have norm : ‖T‖=‖oppositeQuadraticPiece ψ A a (A *ᵥ ((2:k) • u))‖ := by rw [eq,norm_mul,AddChar.norm_apply,one_mul,proj]
  obtain ⟨root,full⟩ := oppositeQuadratic_bounds gauss ψ nontriv odd A sym a ((2:k) • u)
  rw [dual,rank] at root full
  rw [norm]
  refine ⟨fun test ↦ root (test.imp (fun ne ↦ div_ne_zero ne four) (Or.imp_left (mul_ne_zero two))),?_⟩
  exact fun hf hu even ↦ full (by simp [a,hf]) (by rw [hu,mul_zero]) even

end DimensionGrowth
