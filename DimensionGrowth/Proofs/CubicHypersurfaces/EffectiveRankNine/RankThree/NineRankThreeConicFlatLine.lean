/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicAxialPhase

/-! A line exceeding the quartic Weil bound forces both the linear
normal twist and the quadratic tangent-twist condition, as well as
isotropy for the highest axial coefficient. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricConic_flatLine_tests {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {N : ℕ}
    (large : 4<ringChar k) (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun p ↦ eval p c) x t)
    (σ : k) (ns : σ≠0) (v : Vec k N) (l t u : Vec k 3) (nt₀ : t 0≠0) (yu : u 0=0)
    (h w z : Vec k N) (hh : M*ᵥh=v+σ • quadricZeroCentreOutputs B t)
    (hw : M*ᵥw=σ • quadricAxialMixed B t u) (hz : M*ᵥz=σ • quadricZeroCentreOutputs B u)
    (ψ : AddChar k ℂ) (nt : ψ≠1)
    (high : 3*residueSize k^((N:ℝ)-M.rank/2+1/2)<‖∑ a : k,quadricCentredRay F ψ σ v l (t+a • u)‖) :
    quadricAxialLinear M c σ l t u h w=0 ∧ quadricAxialQuadratic M c σ t u h w z=0 ∧ quad M z=0 := by
  obtain ⟨P,cap,first,second,top,norm⟩ := quadricConic_axialPhase (by omega) F M sym B bh c ch model σ ns v l t u nt₀ yu h w z hh hw hz ψ nt
  have deg : P.natDegree=0 := by
    by_contra! nz
    have ne : (P.natDegree:k)≠0 := fun zero ↦ (cap.trans_lt large).not_ge (Nat.le_of_dvd (by omega) ((ringChar.spec k _).mp zero))
    have est := polynomialPhase_weilBound ψ nt P ne
    have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
    rw [norm,Real.rpow_add qp,←Real.sqrt_eq_rpow] at high
    have lim := est.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show P.natDegree-1≤3 by omega) : ((P.natDegree-1:ℕ):ℝ)≤3) (Real.sqrt_nonneg _))
    exact high.not_ge ((mul_le_mul_of_nonneg_right lim (Real.rpow_nonneg qp.le _)).trans_eq (by ring))
  have van (j : ℕ) (pos : 0<j) : P.coeff j=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have nq := top.symm.trans (van 4 (by decide))
  have four : (4:k)≠0 := fun zero ↦ (show 4<ringChar k from large).not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 4).mp (by exact_mod_cast zero)))
  exact ⟨first.symm.trans (van 1 (by decide)),second.symm.trans (van 2 (by decide)),neg_eq_zero.mp ((div_eq_zero_iff.mp nq).resolve_right (mul_ne_zero four (mul_ne_zero ns nt₀)))⟩

end DimensionGrowth
