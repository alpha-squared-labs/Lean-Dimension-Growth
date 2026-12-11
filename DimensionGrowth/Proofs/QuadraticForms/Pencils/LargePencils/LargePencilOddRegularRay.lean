/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! A regular ray of a seven-variable tangent pencil at a fixed nonopposite
scalar pair. The scale sum retains its odd quadratic character. -/
public noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
set_option quotPrecheck false

/-- Uniform cancellation on every regular seven-variable direction,
including directions with identically zero additive scale phase. -/
theorem sevenRegularRay_of_scale (weil : ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ c a d : k,
    ‖∑ x : k, (quadraticChar k x:ℂ)*ψ (c*x^3+a*x+d/x)‖≤C*Real.sqrt (residueSize k)) : ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (F : Poly k (7+2)) (P : Pencil k 7),
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (q : Vec k 2) (σ : k), σ≠0 → regularMember P q → ∀ (v : Vec k 7) (l : Vec k 2),
    ‖∑ t : k,if t=0 then 0 else rayTangentSum ψ F q σ t v l‖≤C*(residueSize k)^4 := by
  obtain ⟨C,p,pos,scale⟩ := weil
  refine ⟨C,max p 2,pos,?_⟩
  intro k _ _ high ψ nt F P model q σ ns reg v l
  have odd : ringChar k≠2 := by omega
  let A := P.matrix q
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr reg
  let b := A⁻¹ *ᵥ fun i ↦ eval q (P.b i)
  let y := A⁻¹ *ᵥ v
  have lift (w : Vec k 7) : A *ᵥ (A⁻¹ *ᵥ w) = w := by rw [mulVec_mulVec,A.mul_nonsing_inv unit,one_mulVec]
  let c := σ*(eval q P.C-quad A b/4)
  let a := dot l q-dot b v/2
  let d := -quad A y/(4*σ)
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
  let G := rayGauss ψ P q
  have rank : A.rank=7 := by simpa using A.rank_of_det_ne_zero reg
  have chi (x : k) : χ x^7=χ x := by
    change (quadraticChar k x:ℂ)^7=_
    rcases quadraticChar_isQuadratic k x with h | h | h <;> rw [show χ x=(quadraticChar k x:ℂ) from rfl,h] <;> norm_num
  have id (t : k) : (if t=0 then 0 else rayTangentSum ψ F q σ t v l)=
      (χ σ*G)*(χ t*ψ (c*t^3+a*t+d/t)) := by
    by_cases z : t=0
    · simp [z,χ]
    rw [ite_eq_right z,rayTangent_freeScale ψ nt odd P model q (mul_ne_zero ns z) v l b y (lift _) (lift _)]
    change ψ _*(χ (σ*t)^A.rank*G)=_
    rw [rank,chi,map_mul]
    have rat : σ*t^3*(eval q P.C-quad A b/4)+t*(dot l q-dot b v/2)-quad A y/(4*(σ*t)) =
        c*t^3+a*t+d/t := by dsimp only [c,a,d]; ring_nf
    rw [rat]
    ring
  have gnorm : ‖G‖=(residueSize k)^(7/2:ℝ) := by
    have z := (quadratic_rank_radical ψ nt odd A ((P.sym₀.smul _).add (P.sym₁.smul _)) 0).1 (fun _ _ ↦ by simp [dot])
    rw [rank] at z
    simpa [G,rayGauss,A,phaseSum,dot,show (7:ℝ)-7/2=7/2 by norm_num] using z
  have normχ : ‖χ σ‖=1 := by
    rcases quadraticChar_isQuadratic k σ with h | h | h
    all_goals change ‖(quadraticChar k σ:ℂ)‖=1
    all_goals first | exact False.elim (ns ((quadraticChar_eq_zero_iff.mp h))) | rw [h]; norm_num
  simp_rw [id]
  rw [←mul_sum,norm_mul,norm_mul,normχ,one_mul,gnorm]
  have bd := scale k (by omega) ψ nt c a d
  have qpos : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ (residueSize k)^(7/2:ℝ)*(C*Real.sqrt (residueSize k)) :=
      mul_le_mul_of_nonneg_left bd (Real.rpow_nonneg qpos.le _)
    _ = C*(residueSize k)^4 := by
      rw [Real.sqrt_eq_rpow,mul_left_comm,←Real.rpow_add qpos]
      norm_num

end DimensionGrowth.Pencil
