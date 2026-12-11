/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRayPhase
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilOddScaleWeil
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddPlane

/-! On a normalized line of the common-factor plane, each nonconstant
cubic-linear-reciprocal phase saves a square root even after both
original endpoints are deleted. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour

theorem normalizedRay_bound :
    ∃ (A : ℝ) (p₀ : ℕ), 0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ (F : Poly k 9) (M : Mat k 6),M.IsSymm → M.rank=4 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (C : Poly k 3),C.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t) →
    ∀ (q : Vec k 3),q 0=1 → ∀ (b v y : Vec k 6),M*ᵥb=quadricZeroCentreOutputs B q →
    M*ᵥy=v → ∀ (l : Vec k 3) (σ u w : k),σ≠0 →
    (eval q C-quad M b/4≠0 ∨ dot l q-dot b v/2≠0 ∨ quad M y≠0) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : k,if t≠0 ∧ (t+u≠0 ∧ t+w≠0) then quadricCentredRay F ψ σ v l (t • q) else 0‖
        ≤ A*residueSize k^(9/2:ℝ) := by
  obtain ⟨A,p,pos,weil⟩ := RegularPencil.torusScale_bound
  refine ⟨A+2,max p 2,by linarith,?_⟩
  intro k _ _ char F M sym rank B bh C ch model q first b v y liftB liftV l σ u w ns live ψ nt
  let c := σ*(eval q C-quad M b/4)
  let a := dot l q-dot b v/2
  let d := -quad M y/(4*σ)
  let Q := residueSize k
  let G := ∑ x : Vec k 6,ψ (quad M x)
  let f (t : k) : ℂ := if t=0 then 0 else ψ (c*t^3+a*t+d/t)
  have odd : ringChar k≠2 := by omega
  have four : (4:k)≠0 := by
    rw [show (4:k)=2*2 by ring]
    exact mul_ne_zero (Ring.two_ne_zero odd) (Ring.two_ne_zero odd)
  have coeff : c≠0 ∨ a≠0 ∨ d≠0 := live.imp (mul_ne_zero ns) (Or.imp_right
    (fun nz ↦ div_ne_zero (neg_ne_zero.mpr nz) (mul_ne_zero four ns)))
  have full : ‖∑ t : k,f t‖≤A*Real.sqrt Q := by
    simpa only [f,Q,Nat.mul_one,pow_one] using
      weil k ((le_max_left ..).trans_lt char) ψ nt c a d 1 (Or.inl rfl) coeff
  have amp (t : k) : ‖f t‖≤1 := by by_cases z : t=0 <;> simp [f,z,AddChar.norm_apply]
  let e : Vec k 2 := Pi.single 0 1
  let u' : Vec k 2 := Pi.single 0 u
  let w' : Vec k 2 := Pi.single 0 w
  have cut := MovingRadical.maskedScale (isHomogeneous_X k (0:Fin 2)) e u' w' f
    _ 1 zero_le_one amp full (mul_nonneg pos.le (Real.sqrt_nonneg _))
  have point (t : k) : (if t≠0 ∧ (t+u≠0 ∧ t+w≠0) then quadricCentredRay F ψ σ v l (t • q) else 0)=
      G*(if eval (t • e+u') (X 0)≠0 ∧ eval (t • e+w') (X 0)≠0 then f t else 0) := by
    have mask : (eval (t • e+u') (X 0)≠0 ∧ eval (t • e+w') (X 0)≠0) ↔ t+u≠0 ∧ t+w≠0 := by simp [e,u',w']
    simp only [mask]
    by_cases nz : t≠0
    · by_cases ends : t+u≠0 ∧ t+w≠0
      · rw [ite_eq_left ⟨nz,ends⟩,ite_eq_left ends]
        simpa only [f,ite_eq_right nz,G,c,a,d] using
          normalizedRay F M sym rank B bh C ch model q first b v y liftB liftV l σ t ns nz ψ nt odd
      · rw [ite_eq_right (fun h ↦ ends h.2),ite_eq_right ends,mul_zero]
    · simp [f,not_ne_iff.mp nz]
  have normG : ‖G‖=Q^4 := by
    have eq := (quadratic_rank_radical ψ nt odd M sym 0).1 (fun _ _ ↦ by simp [dot])
    rw [rank] at eq
    norm_num [G,Q,phaseSum,dot] at eq ⊢
    exact eq
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have qp : 0<Q := zero_lt_one.trans_le one
  simp_rw [point]
  rw [←mul_sum,norm_mul,normG]
  apply (mul_le_mul_of_nonneg_left cut (pow_nonneg qp.le 4)).trans
  simp only [Nat.cast_one,mul_one]
  change Q^4*(A*Real.sqrt Q+2)≤(A+2)*Q^(9/2:ℝ)
  rw [show (9/2:ℝ)=(4:ℕ)+1/2 by norm_num,Real.rpow_add qp,Real.rpow_natCast,←Real.sqrt_eq_rpow]
  nlinarith only [mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr one) (pow_nonneg qp.le 4)]

end DimensionGrowth.NineRankFour
