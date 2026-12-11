/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalPlaneCoefficients
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddDirections
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilOddScaleWeil
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! At tangent rank six a nonzero linear or reciprocal coefficient gives
square-root cancellation on the actual punctured scale fibre. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k] {N : ℕ}

theorem evenDirectionWeil (N : ℕ) : ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)],p₀<ringChar k → ∀ (P : Pencil k N) (I : Fin 6 ↪ Fin N) (F : Poly k (N+2)),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (q : Vec k 2),(P.matrix q).rank=6 → ((P.matrix q).submatrix I I).det≠0 → eta P q=0 →
    ∀ (σ : k),σ≠0 → ∀ (v : Vec k N) (l : Vec k 2),let Q := principalPencil P I
    (eval q (rayLinearForm Q (v ∘ I) l)≠0 ∨ eval q (rayInverseForm Q (v ∘ I))≠0) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ‖∑ t : k,if t=0 then 0 else rayTangentSum ψ F q σ t v l‖≤
        C*residueSize k^((N:ℝ)-6/2+1/2) := by
  obtain ⟨C,p,pc,scale⟩ := RegularPencil.torusScale_bound
  refine ⟨C,max p 2,pc,?_⟩
  intro k _ _ _ large P I F model q rk nd van σ ns v l Q varies ψ nt
  have odd : ringChar k≠2 := by omega
  let A := P.matrix q
  let G := rayGauss ψ P q
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  obtain ⟨b,bq⟩ := (radicalRestriction_zero_iff A sym _).mp van
  by_cases can : radicalRestriction A v=0
  swap
  · have dead (t : k) : rayTangentSum ψ F q σ t v l=0 := by
      by_contra live
      have h := rayTangent_compatible ψ nt odd P model q σ t v l live
      change _ • eta P q+radicalRestriction A v=0 at h
      simp only [van,smul_zero,zero_add] at h;exact can h
    simp only [dead,ite_self,sum_const_zero,norm_zero];exact mul_nonneg pc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨y,vy⟩ := (radicalRestriction_zero_iff A sym _).mp can
  let c := σ*(eval q P.C-quad A b/4)
  let a := dot l q-dot b v/2
  let d := -quad A y/(4*σ)
  have h4 : (4:k)≠0 := by rw [show (4:k)=2*2 by ring];exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  have live : c≠0 ∨ a≠0 ∨ d≠0 := by
    obtain ⟨left,right⟩ := liftedRayCoefficients P I q rk nd v l b y bq vy
    rcases varies with neq|neq
    · exact Or.inr (Or.inl (fun z ↦ neq (left.trans (by change _*a=0;rw [z,mul_zero]))))
    · apply Or.inr (Or.inr (div_ne_zero (neg_ne_zero.mpr ?_) (mul_ne_zero h4 ns)))
      exact fun z ↦ neq (right.trans (by rw [show quad (P.matrix q) y=0 from z,mul_zero]))
  have value (t : k) : (if t=0 then 0 else rayTangentSum ψ F q σ t v l)=
      G*(if t=0 then 0 else ψ (c*t^3+a*t+d/t)) := by
    by_cases z : t=0
    · simp [z]
    rw [ite_eq_right z,ite_eq_right z,rayTangent_freeScale ψ nt odd P model q (mul_ne_zero ns z) v l b y bq vy,rk]
    have ch : (quadraticChar k (σ*t):ℂ)^6=1 := by
      have sq : (quadraticChar k (σ*t):ℂ)^2=1 := by exact_mod_cast quadraticChar_sq_one (mul_ne_zero ns z)
      rw [show (6:ℕ)=2*3 by decide,pow_mul,sq,one_pow]
    have eq : σ*t^3*(eval q P.C-quad A b/4)+t*(dot l q-dot b v/2)-quad A y/(4*(σ*t))=c*t^3+a*t+d/t := by
      dsimp only [c,a,d];ring_nf
    rw [ch,one_mul,eq,mul_comm]
  have normG : ‖G‖=residueSize k^((N:ℝ)-6/2) := by
    have eq := (quadratic_rank_radical ψ nt odd A sym 0).1 (fun _ _ ↦ by simp [dot])
    simpa [G,rayGauss,A,phaseSum,dot,rk] using eq
  simp_rw [value]
  rw [←mul_sum,norm_mul,normG]
  have est := scale k (by omega) ψ nt c a d 1 (Or.inl rfl) live
  simp only [Nat.mul_one,pow_one] at est
  apply (mul_le_mul_of_nonneg_left est (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq
  rw [Real.sqrt_eq_rpow,Real.rpow_add (show 0<residueSize k from Nat.cast_pos.mpr Fintype.card_pos)]
  unfold residueSize;ring

end DimensionGrowth.MovingRadical
