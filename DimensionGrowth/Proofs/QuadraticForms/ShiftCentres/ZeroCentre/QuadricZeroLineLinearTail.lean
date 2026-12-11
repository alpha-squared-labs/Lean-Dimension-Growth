/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineTopGrid

/-! Separating the two explicitly omitted ratio endpoints from the full
top term. The remainder is uniformly bounded by 2 q^(N-1) for each U. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

open scoped Classical in
theorem quadricZeroLine_full_minus_endpoints (ψ : AddChar k ℂ) (nontriv : ψ≠1) (a b c : k) :
    (∑ ρ ∈ quadricZeroCentreRatios k, ∑ x : k, ψ (a*x+b*ρ+c)) -
        (if a=0 ∧ b=0 then (Fintype.card k:ℂ)^2*ψ c else 0) =
      -(if a=0 then (Fintype.card k:ℂ) else 0)*ψ c*(1+ψ b) := by
  rw [quadricZeroLine_linear_sum ψ nontriv]
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb] <;> ring

open scoped Classical in
/-- For a common line with zero cubic leading term, subtracting the
full top contribution leaves only the two excluded ratio endpoints. -/
theorem quadricZeroLine_fixedU_tail [NeZero (2:k)] (pos : 1 ≤ N) (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (rank : 2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (g : Vec k 2) (ng : g ≠ 0) (root : ∀ i, eval g (quadricZeroCentreRestriction B i)=0)
    (van : eval (quadricZeroLineDirection N g) F=0)
    (h w : Vec k (N+3)) (openY : (back (m:=N) h) 0≠0) (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (u : k) (unit : u≠0) (comp : quadricZeroLineZeroOutput M B h w u) :
    let d : Vec k N := front h
    let p : Vec k 3 := back h
    let v : Vec k N := front w
    let l : Vec k 3 := back w
    let row := quadricZeroCentreFixedUSum M B C d v p l ψ u (quadricZeroCentreEndpointMask {t : Vec k 3 | t 0 ≠ 0} p)
    ‖row-(if quadricZeroLineTopTwists F g h w u then (Fintype.card k:ℂ)^N*ψ (u*eval h F) else 0)‖ ≤
      2*(Fintype.card k:ℝ)^(N-1) := by
  intro d p v l row
  let q : ℂ := Fintype.card k
  have nq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let ray := quadricZeroLineDirection N g
  let a := dot w ray+u*eval h (quadricZeroLineMixedPolynomial F ray)
  let b := -(dot w h+2*u*eval h F)
  let c := u*eval h F
  let P := quadricZeroLineTopTwists F g h w u
  have which : P ↔ a=0 ∧ b=0 := and_congr_right fun _ ↦ neg_eq_zero.symm
  have value : row=(q^N/q^2)*(∑ ρ ∈ quadricZeroCentreRatios k, ∑ x : k, ψ (a*x+b*ρ+c)) := by
    dsimp only [row]
    rw [quadricZeroLine_fixedU_explicit F cubic M sym B hom C model rank g ng root d p
      v l ψ nontriv u unit comp,show Fin.append d p=h from Fin.append_castAdd_natAdd,
      show Fin.append v l=w from Fin.append_castAdd_natAdd]
    congr 1
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.filter_true_of_mem (fun x _ ↦ quadricZeroLine_yMask p openY ρ hρ (x • g))]
    simp only [van,mul_zero,zero_div,zero_mul,zero_add,ray,a,b,c,sub_eq_add_neg,neg_mul]
  have main : (if P then q^N*ψ c else 0)=(q^N/q^2)*(if a=0 ∧ b=0 then q^2*ψ c else 0) := by
    rw [which]
    split_ifs
    · field_simp
    · simp
  change ‖row-(if P then q^N*ψ c else 0)‖ ≤ _
  rw [value,main,←mul_sub,quadricZeroLine_full_minus_endpoints ψ nontriv]
  by_cases zero : a=0
  · rw [ite_eq_left zero]
    have re : ‖1+ψ b‖ ≤ 2 := (norm_add_le ..).trans (by simp; norm_num)
    have power : q^N/q^2*q=q^(N-1) := by
      rw [show q^N=q^(N-1)*q from by rw [←pow_succ,Nat.sub_add_cancel pos]]
      field_simp
    have tidy : q^N/q^2*(-(Fintype.card k:ℂ)*ψ c*(1+ψ b))=-(q^(N-1)*ψ c*(1+ψ b)) := by
      change q^N/q^2*(-q*ψ c*(1+ψ b))=_
      linear_combination -ψ c*(1+ψ b)*power
    rw [tidy,norm_neg,norm_mul,norm_mul,AddChar.norm_apply,mul_one,norm_pow,show ‖q‖=(Fintype.card k:ℝ) from Complex.norm_natCast _,
      mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left re (by positivity)
  · simp [zero]

end DimensionGrowth
