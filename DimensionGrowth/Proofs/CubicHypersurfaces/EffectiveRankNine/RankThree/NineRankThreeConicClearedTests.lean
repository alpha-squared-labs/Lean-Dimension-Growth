/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicLargePair

/-! Cancelling the common barycentric denominator expresses the two
flat coefficients by polynomial conditions on the original frequency. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)]

theorem quadricConic_clearedTests (M : Mat k 6) (sym : M.IsSymm) (c : Poly k 3) (σ : k) (ns : σ≠0)
    (l t u : Vec k 3) (nt : t 0≠0) (x W Z : Vec k 6)
    (linear : quadricAxialLinear M c σ l t u x (σ • W)=0)
    (quadratic : quadricAxialQuadratic M c σ t u x (σ • W) (σ • Z)=0) :
    σ^2*(4*t 0*(gradientAt c u ⬝ᵥ t)-W ⬝ᵥ (M*ᵥW))-2*(Z ⬝ᵥ (σ • (M*ᵥx)))=0 ∧
    4*t 0*(σ^2*eval t (polar c u)+(σ • l) ⬝ᵥ u)-2*(W ⬝ᵥ (σ • (M*ᵥx)))=0 := by
  have two : (2:k)≠0 := NeZero.ne _
  have four : (4:k)≠0 := by rw [show (4:k)=2*2 by norm_num];exact mul_ne_zero two two
  have den : 4*(σ*t 0)≠0 := mul_ne_zero four (mul_ne_zero ns nt)
  have q := (eq_div_iff den).mp (sub_eq_zero.mp quadratic)
  have l' := (eq_div_iff den).mp (sub_eq_zero.mp linear)
  change σ*eval u (polar c t)*(4*(σ*t 0))=quad M (σ • W)+(σ • Z) ⬝ᵥ M*ᵥx+x ⬝ᵥ M*ᵥ(σ • Z) at q
  change (σ*eval t (polar c u)+l ⬝ᵥ u)*(4*(σ*t 0))=(σ • W) ⬝ᵥ M*ᵥx+x ⬝ᵥ M*ᵥ(σ • W) at l'
  rw [eval_polar_eq_dot_gradient,show dot t (gradientAt c u)=gradientAt c u ⬝ᵥ t from dotProduct_comm ..] at q
  have asQuad (v : Vec k 6) : quad M v=v ⬝ᵥ M*ᵥv := rfl
  have comm (v : Vec k 6) : x ⬝ᵥ M*ᵥv=v ⬝ᵥ M*ᵥx := sym.dotProduct_mulVec_comm
  simp only [asQuad,smul_dotProduct,mulVec_smul,dotProduct_smul,smul_eq_mul,
    comm W,comm Z] at q l' ⊢
  exact ⟨by linear_combination q,by linear_combination l'⟩

end DimensionGrowth
