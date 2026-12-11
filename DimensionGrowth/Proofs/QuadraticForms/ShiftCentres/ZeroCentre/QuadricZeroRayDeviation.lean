/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRaySum

/-! Uniform pointwise error after subtracting the full terms of every
rational common binary direction, for the original two open endpoints. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {N : ℕ}

def quadricZeroRayTop (F : Poly k (N+3)) (g : Vec k 2) (h w : Vec k (N+3)) (u : k) : Prop :=
  eval (quadricZeroLineDirection N g) F=0 ∧ quadricZeroLineTopTwists F g h w u

open scoped Classical in
theorem quadricZeroRay_scalar_deviation (ψ : AddChar k ℂ) (nontriv : ψ≠1) (a A b c : k) :
    ‖(∑ ρ ∈ quadricZeroCentreRatios k, ∑ x : k, ψ ((a/(ρ*(1-ρ)))*x^3+A*x+b*ρ+c)) -
        (if a=0 ∧ A=0 ∧ b=0 then (Fintype.card k:ℂ)^2*ψ c else 0)‖ ≤ 3*(residueSize k)^(3/2:ℝ) := by
  classical
  let Q := residueSize k
  have pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1 ≤ Q := by
    change 1 ≤ (Fintype.card k:ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos)
  have lower : Q ≤ Q^(3/2:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤3/2)
  change _ ≤ 3*Q^(3/2:ℝ)
  by_cases zero : a=0
  · simp only [zero,zero_div,zero_mul,zero_add,true_and]
    rw [quadricZeroLine_full_minus_endpoints ψ nontriv]
    by_cases hit : A=0
    · rw [ite_eq_left hit,norm_mul,norm_mul,norm_neg,Complex.norm_natCast,AddChar.norm_apply,mul_one]
      have sum : ‖1+ψ b‖ ≤ 2 := (norm_add_le ..).trans (by simp; norm_num)
      change Q*‖1+ψ b‖ ≤ _
      exact (mul_le_mul_of_nonneg_left sum pos.le).trans (by linarith)
    · simp [hit]; positivity
  · rw [ite_eq_right (fun h ↦ zero h.1),sub_zero]
    have raw := quadricZeroLine_cubic_bound ψ nontriv a A b c zero
    have square : (Q^(3/2:ℝ))^2=Q^3 := by
      rw [←Real.rpow_mul_natCast pos.le,show (3/2:ℝ)*(2:ℕ)=3 by norm_num]
      exact Real.rpow_natCast Q 3
    change _ ≤ 6*Q^3 at raw
    nlinarith [Real.rpow_nonneg pos.le (3/2:ℝ),sq_nonneg (Q^(3/2:ℝ))]

open scoped Classical in
theorem quadricZeroRay_fixedU_deviation [NeZero (2:k)] (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3)
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (nz : ∃ i, quadricZeroCentreRestriction B i≠0) (h w : Vec k (N+3)) (hp : (back (m:=N) h) 0≠0)
    (ψ : AddChar k ℂ) (nontriv : ψ≠1) (u : k) (unit : u≠0) (compat : quadricZeroLineZeroOutput M B h w u) :
    let d : Vec k N := front h
    let v : Vec k N := front w
    let p : Vec k 3 := back h
    let l : Vec k 3 := back w
    let row := quadricZeroCentreFixedUSum M B C d v p l ψ u (quadricZeroCentreEndpointMask {t : Vec k 3 | t 0 ≠ 0} p)
    let A := quadricZeroCentreRays (quadricZeroCentreRestriction B)
    ‖row-(∑ γ ∈ A, if quadricZeroRayTop F γ.rep h w u then (Fintype.card k:ℂ)^N*ψ (u*eval h F) else 0)‖ ≤
      9*(residueSize k)^((N:ℝ)-1/2) := by
  classical
  intro d v p l row A
  let q : ℂ := Fintype.card k
  let Q := residueSize k
  let E := Q^(3/2:ℝ)
  have pos : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1 ≤ Q := by
    change 1 ≤ (Fintype.card k:ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos)
  have lower : Q ≤ E := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤3/2)
  have scale (z : ℂ) (bound : ‖z‖ ≤ 9*E) : ‖(q^N/q^2)*z‖ ≤ 9*Q^((N:ℝ)-1/2) := by
    rw [norm_mul,norm_div,norm_pow,norm_pow,show ‖q‖=Q from Complex.norm_natCast _]
    calc
      _ ≤ Q^N/Q^2*(9*E) := mul_le_mul_of_nonneg_left bound (by positivity)
      _ = _ := by
        rw [←Real.rpow_natCast Q N,←Real.rpow_natCast Q 2,←Real.rpow_sub pos,mul_left_comm]
        dsimp only [E]
        rw [←Real.rpow_add pos]
        congr 2
        push_cast
        ring
  let point := quadricZeroRayOrigin M B C d v p l ψ u
  let f (γ : Point k 2) := quadricZeroRayFull M B C d v p l ψ u γ.rep
  let t (γ : Point k 2) := if quadricZeroRayTop F γ.rep h w u then q^2*ψ (u*eval h F) else 0
  have pointNorm : ‖point‖ ≤ Q := quadricZeroRay_origin_bound M B C d v p l ψ u
  have each (γ : Point k 2) (inA : γ∈A) : ‖f γ-t γ‖ ≤ 3*E := by
    let g := quadricZeroLineDirection N γ.rep
    let a := dot w g+u*eval h (quadricZeroLineMixedPolynomial F g)
    let b := -(dot w h+2*u*eval h F)
    let c := u*eval h F
    let leading := u*eval g F
    have which : quadricZeroRayTop F γ.rep h w u ↔ leading=0 ∧ a=0 ∧ b=0 := by
      simp only [quadricZeroRayTop,quadricZeroLineTopTwists,leading,mul_eq_zero,unit,false_or,a,b,g,neg_eq_zero]
    have eq := quadricZeroRay_full_explicit F cubic M sym B hom C model d v p l ψ u compat γ.rep
      ((quadricZeroCentre_mem_rays _ _).mp inA)
    dsimp only at eq
    rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd] at eq
    have mainEq : t γ=(if leading=0 ∧ a=0 ∧ b=0 then (Fintype.card k:ℂ)^2*ψ c else 0) := by
      dsimp only [t]
      by_cases hit : leading=0 ∧ a=0 ∧ b=0
      · rw [ite_eq_left (which.mpr hit),ite_eq_left hit]
      · rw [ite_eq_right (fun ht ↦ hit (which.mp ht)),ite_eq_right hit]
    change ‖quadricZeroRayFull M B C d v p l ψ u γ.rep-t γ‖ ≤ _
    rw [eq,mainEq]
    exact quadricZeroRay_scalar_deviation ψ nontriv leading a b c
  have sumBound : ‖(point+∑ γ ∈ A, (f γ-point))-(∑ γ ∈ A,t γ)‖ ≤ 9*E := by
    rw [add_sub_assoc,←Finset.sum_sub_distrib]
    have per (γ : Point k 2) (hγ : γ∈A) : ‖(f γ-point)-t γ‖ ≤ 3*E+Q := by
      rw [sub_right_comm]
      exact (norm_sub_le ..).trans (add_le_add (each γ hγ) pointNorm)
    have size : (A.card:ℝ) ≤ 2 := by exact_mod_cast quadricZeroCentre_rays_card _ (fun i ↦ homogeneous_linearPullback _ (hom i)) nz
    calc
      _ ≤ ‖point‖+∑ γ ∈ A, ‖(f γ-point)-t γ‖ := (norm_add_le ..).trans (add_le_add le_rfl (norm_sum_le ..))
      _ ≤ Q+∑ _γ ∈ A, (3*E+Q) := add_le_add pointNorm (Finset.sum_le_sum per)
      _ = Q+A.card*(3*E+Q) := by simp [mul_add]
      _ ≤ Q+2*(3*E+Q) := by gcongr
      _ ≤ 9*E := by linarith
  have nq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have mulTop : (∑ γ ∈ A, if quadricZeroRayTop F γ.rep h w u then q^N*ψ (u*eval h F) else 0)=
      (q^N/q^2)*(∑ γ ∈ A,t γ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    dsimp only [t]
    split_ifs
    · field_simp
    · simp
  have rowEq : row=(q^N/q^2)*(point+∑ γ ∈ A,(f γ-point)) :=
    quadricZeroCentre_fixedU_ray_sum M sym B hom C d v p l hp ψ nontriv u unit compat
  rw [rowEq,mulTop,←mul_sub]
  exact scale _ sumBound

end DimensionGrowth
