/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalEssential
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalGauss
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundVertexFrame
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! The one-output regular-centre estimate on the original scalar grid,
using the rational section vertex and its four normal coordinates. -/

public noncomputable section
open Matrix MvPolynomial Module Finset
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k] {n N : ℕ}

theorem original_pair (F : Poly k n) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4)
    (M : Mat k N) (sym : M.IsSymm) (B : Vec k 4 →ₗ[k] Vec k N)
    (onto : Function.Surjective (M.mulVecLin.range.mkQ.comp B)) (C : Poly k 4)
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C)
    (O : Set (Vec k 4)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (h w : Vec k n) (b r : k) (den : b+r≠0) :
    ‖phaseSum ψ {x | appendMask {y | (L y).2∈O} h x ∧ coeff (L h).2 (L x).2 b r≠0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)‖ ≤ 2*residueSize k^((4:ℝ)+M.rank/2) := by
  let d := (L h).1
  let p := (L h).2
  let v := normalCovector L w
  let l (t : Vec k 4) := dot (tangentCovector L w) t
  let Q (t : Vec k 4) := eval t C
  have shift (x t) : L.symm (x,t)+h=L.symm (x+d,t+p) := by
    apply L.injective
    rw [map_add,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    rfl
  have form (x t) : eval (L.symm (x,t)) F=block M B Q x t := model x t
  have eq : phaseSum ψ {x | appendMask {y | (L y).2∈O} h x ∧ coeff (L h).2 (L x).2 b r≠0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)=
      ∑ t : Vec k 4,if t∈({u | u∈O ∧ u+p∈O} : Set _) ∧ coeff p t b r≠0 then
        ∑ x : Vec k N,ψ (b*block M B Q x t+r*block M B Q (x+d) (t+p)+dot v x+l t) else 0 := by
    unfold phaseSum
    rw [←L.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
    apply sum_congr rfl
    intro t _
    simp only [LinearEquiv.coe_toEquiv,appendMask,Set.mem_ofPred_eq,shift,LinearEquiv.apply_symm_apply,form,endpoint_dualFrame]
    split_ifs with yes
    · apply sum_congr rfl;intro x _;congr 1;dsimp only [v,l];ring
    · simp
  rw [eq]
  let S := {t | t∈O ∧ t+p∈O}
  apply le_trans (le_of_eq ?_) (regular_pair_bound ψ nt odd M sym B onto Q d v p l b r den S)
  apply congrArg norm
  apply sum_congr rfl
  intro t _
  by_cases yes : (t∈O ∧ t+p∈O) ∧ coeff p t b r≠0 <;> simp [S,yes]

theorem original_average (F : Poly k n) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4)
    (M : Mat k N) (sym : M.IsSymm) (B : Vec k 4 →ₗ[k] Vec k N)
    (onto : Function.Surjective (M.mulVecLin.range.mkQ.comp B)) (C : Poly k 4)
    (model : ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C)
    (O : Set (Vec k 4)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (h w : Vec k n) :
    ‖scalarPiece ψ F {y | (L y).2∈O} (fun z x b r ↦ b*r*(b+r)≠0 ∧ coeff (L z).2 (L x).2 b r≠0) h w‖ ≤
      2*residueSize k^((4:ℝ)+M.rank/2) := by
  let K := 2*residueSize k^((4:ℝ)+M.rank/2)
  have cap (b r : k) : ‖phaseSum ψ {x | appendMask {y | (L y).2∈O} h x ∧ b*r*(b+r)≠0 ∧ coeff (L h).2 (L x).2 b r≠0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)‖ ≤ K := by
    by_cases ok : b*r*(b+r)≠0
    · simpa [ok] using original_pair F L M sym B onto C model O ψ nt odd h w b r (right_ne_zero_of_mul ok)
    · simpa [phaseSum,ok,K,residueSize] using (mul_nonneg (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg (Nat.cast_nonneg (Fintype.card k)) ((4:ℝ)+M.rank/2)))
  let q := (Fintype.card k:ℝ)
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  rw [scalarPiece,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (Finset.sum_le_sum fun b _ ↦
    (norm_sum_le ..).trans (Finset.sum_le_sum fun r _ ↦ cap b r))) (by positivity)).trans
  change q⁻¹^2 * (∑ _ : k,∑ _ : k,K) ≤ K
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change q⁻¹^2*(q*(q*K))≤K
  field_simp;exact le_rfl

end DimensionGrowth.QuadricFourNormal
