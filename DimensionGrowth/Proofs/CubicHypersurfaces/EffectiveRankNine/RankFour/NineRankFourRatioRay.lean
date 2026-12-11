/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRayPhase
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightScaleEndpoints

/-! Completing the original ratio and normal scale together permits
the endpoint constant 2 U F(h) + w⋅h as an additional active coefficient. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour

theorem ratioRay {k : Type} [Field k] [Fintype k]
    (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t)
    (q : Vec k 3) (first : q 0=1) (b v y : Vec k 6) (liftB : M*ᵥb=quadricZeroCentreOutputs B q)
    (liftV : M*ᵥy=v) (l : Vec k 3) (U H V j : k) (nu : U≠0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (active : eval q C-quad M b/4≠0 ∨ dot l q-dot b v/2≠0 ∨ 2*U*H+V≠0 ∨ quad M y≠0) :
    ‖∑ r : k,∑ t : k,if r≠0 ∧ r≠1 ∧ t≠0 ∧ (t-r*j≠0 ∧ t+(1-r)*j≠0) then
      ψ (U*(1-2*r)*H-r*V)*quadricCentredRay F ψ (U/(r*(1-r))) v l (t • q) else 0‖
      ≤9*residueSize k^(11/2:ℝ) := by
  let G := ∑ x : Vec k 6,ψ (quad M x)
  let c := eval q C-quad M b/4
  let a := dot l q-dot b v/2
  let d := -quad M y/4
  let κ := 2*U*H+V
  let keep (r t : k) : Prop := t-r*j≠0 ∧ t+(1-r)*j≠0
  have mask (s : k) (ns : s≠0) : (movingScaleExcluded U keep s).card≤6 := by
    have eq : keep=movingEightScaleEndpoints (1:Polynomial k) U (-1) 0 j := by
      funext r t
      simp [keep,movingEightScaleEndpoints]
    rw [eq]
    simpa using movingEight_scaleEndpoints_card (1:Polynomial k) one_ne_zero U (-1) 0 j nu (Or.inl (neg_ne_zero.mpr one_ne_zero)) s ns
  have four : (4:k)≠0 := by
    rw [show (4:k)=2*2 by ring]
    exact mul_ne_zero (Ring.two_ne_zero odd) (Ring.two_ne_zero odd)
  have good : c≠0 ∨ a≠0 ∨ κ≠0 ∨ d≠0 ∨ Odd 0 := active.imp_right (Or.imp_right (Or.imp_right
    fun zy ↦ Or.inl (div_ne_zero (neg_ne_zero.mpr zy) four)))
  have scale := (movingEight_scaleRatioRows ψ nt odd U c a d κ nu 0 keep 6 mask).1 good
  let S := movingEightScalePairSum ψ U c a d κ (fun s ↦ (quadraticChar k s:ℂ)^0) keep
  have identity : (∑ r : k,∑ t : k,if r≠0 ∧ r≠1 ∧ t≠0 ∧ keep r t then
      ψ (U*(1-2*r)*H-r*V)*quadricCentredRay F ψ (U/(r*(1-r))) v l (t • q) else 0)=
      (G*ψ (U*H))*S := by
    simp only [S,movingEightScalePairSum,mul_sum]
    apply sum_congr rfl;intro r _
    apply sum_congr rfl;intro t _
    split_ifs with live
    · let σ := U/(r*(1-r))
      have ns : σ≠0 := div_ne_zero nu (mul_ne_zero live.1 (sub_ne_zero.mpr live.2.1.symm))
      rw [normalizedRay F M sym rk B bh C ch model q first b v y liftB liftV l _ t ns live.2.2.1 ψ nt odd,pow_zero,one_mul]
      have same : (U*(1-2*r)*H-r*V)+(σ*c*t^3+a*t+(-quad M y/(4*σ))/t)=
          U*H+(σ*c*t^3+a*t+d/(σ*t)-κ*r) := by simp only [d,κ,div_eq_mul_inv,_root_.mul_inv_rev];ring
      have product := congrArg ψ same
      rw [AddChar.map_add_eq_mul ψ (U*(1-2*r)*H-r*V),AddChar.map_add_eq_mul ψ (U*H)] at product
      change ψ (U*(1-2*r)*H-r*V)*(G*ψ (σ*c*t^3+a*t+(-quad M y/(4*σ))/t))=
        G*ψ (U*H)*ψ (σ*c*t^3+a*t+d/(σ*t)-κ*r)
      linear_combination G*product
    · simp
  let Q := residueSize k
  have normG : ‖G‖=Q^4 := by
    have e := (quadratic_rank_radical ψ nt odd M sym 0).1 (fun _ _ ↦ by simp [dot])
    rw [rk] at e
    norm_num [G,Q,phaseSum,dot] at e ⊢
    exact e
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have qp : 0<Q := zero_lt_one.trans_le one
  change ‖∑ r : k,∑ t : k,if r≠0 ∧ r≠1 ∧ t≠0 ∧ keep r t then _ else 0‖≤_
  rw [identity,norm_mul,norm_mul,AddChar.norm_apply,mul_one,normG]
  apply (mul_le_mul_of_nonneg_left scale (pow_nonneg qp.le 4)).trans
  change Q^4*(Q*((6:ℕ)+3*Real.sqrt Q))≤9*Q^(11/2:ℝ)
  rw [show (11/2:ℝ)=(5:ℕ)+1/2 by norm_num,Real.rpow_add qp,Real.rpow_natCast,←Real.sqrt_eq_rpow]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr one) (pow_nonneg qp.le 5)]

end DimensionGrowth.NineRankFour
