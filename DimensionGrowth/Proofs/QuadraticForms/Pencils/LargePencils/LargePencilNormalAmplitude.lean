/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPlane
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentCubic

/-! At fixed endpoint scalars a bound in the normal plane contributes
its exponent in addition to the tangent Gauss exponent m/2. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {m : ℕ}

theorem regularPairTerm_of_normalBound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (m+2)} (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k (m+2)) (a : Vec k 2) (live : a 0*a 1*(a 0+a 1)≠0) (C γ : ℝ)
    (bound : let σ := a 0+a 1
             let r := a 1/σ
             let f := w+(σ*r*(1-r)) • gradientAt F h
             ‖∑ t : Vec k 2,if regularMember P t ∧ rayEndpointPair P (back (m:=m) h) r t then
               (quadraticChar k (P.matrix t).det:ℂ)*ψ (σ*pencilPhase P (σ⁻¹ • front (n:=2) f) 0 t+
                 dot (back (m:=m) f) t) else 0‖ ≤ C*residueSize k^γ) :
    ‖regularPairTerm ψ F P h w a‖ ≤ C*residueSize k^((m:ℝ)/2+γ) := by
  have ns := (mul_ne_zero_iff.mp live).2
  have sign : ‖(quadraticChar k (a 0+a 1):ℂ)‖=1 := by
    rcases quadraticChar_dichotomy ns with eq|eq <;> rw [eq] <;> norm_num
  have gauss : ‖∑ z : k,ψ (z^2)‖=Real.sqrt (residueSize k) := by
    simpa using squareGaussian_norm ψ nt odd 1 0 one_ne_zero
  have qp : 0 < residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  have power : (Real.sqrt (residueSize k))^m=residueSize k^((m:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast qp.le]
    ring_nf
  unfold regularPairTerm
  split_ifs with hit
  case neg => exact (hit live).elim
  rw [regularCentre_fixedPair_plane ψ nt odd hom P model h w (a 0) (a 1) ns]
  simp only [norm_mul,norm_pow,AddChar.norm_apply,sign,gauss,one_pow,one_mul,power]
  have le := mul_le_mul_of_nonneg_left bound (Real.rpow_nonneg qp.le ((m:ℝ)/2))
  exact le.trans_eq (by rw [Real.rpow_add qp]; ring)

end DimensionGrowth.Pencil
