/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayCurve

/-! The linear coefficient at U=0 fixes the actual normal frequency independently of the radical frequency. At most two exceptional scales can lose cancellation outside the constant-phase equations. -/
public noncomputable section
open Module Matrix MvPolynomial Finset Submodule
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.MaskedRay
variable {k : Type} [Field k] [Fintype k] {m E : ℕ}

theorem fixedDeletedRay_exceptional (M : EndpointOpen k) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k (m+2)) (P : Pencil k m)
    (divisor : rayDivisor M E) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k (m+2)) (apart : q 0*(back (m:=m) (n:=2) h) 1-q 1*(back (m:=m) (n:=2) h) 0≠0) (b y d : Vec k m)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) w)
    (gd : (P.matrix q) *ᵥ d=front (n:=2) (gradientAt F h)) :
    let Q := residueSize k
    let G := Q^((m:ℝ)-(P.matrix q).rank/2)
    let S := (Fintype.card k:ℂ)⁻¹^2*∑ u : k,if u=0 then 0 else fixedDeletedRay ψ F M q h w u
    (dot (back (m:=m) (n:=2) w) q-dot b (front (n:=2) w)/2≠0 ∨ quad (P.matrix q) y≠0) →
      ‖S‖≤G*((2*E+8:ℕ)+3*Real.sqrt Q) := by
  intro Q G S outside
  let A := P.matrix q
  let e := back (m:=m) (n:=2) (gradientAt F h)
  let l := back (m:=m) (n:=2) w
  let Y (u : k) := u • d+y
  let T (u : k) : ℂ := if u=0 then 0 else fixedDeletedRay ψ F M q h w u
  let cut (u : k) := dot (u • e+l) q-dot b (A *ᵥ Y u)/2=0 ∧ quad A (Y u)=0
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have nonneg : 0≤G := Real.rpow_nonneg pos.le _
  have lift (u : k) : A *ᵥ Y u=front (n:=2) (w+u • gradientAt F h) := by
    change (P.matrix q) *ᵥ (u • d+y)=_
    rw [mulVec_add,mulVec_smul,gd,vy,add_comm]
    rfl
  have normal (u : k) : back (m:=m) (n:=2) (w+u • gradientAt F h)=u • e+l := add_comm ..
  have hi (u : k) : ‖T u‖≤Q*(Q*G) := by
    by_cases nu : u=0
    · simpa [T,nu] using mul_nonneg pos.le (mul_nonneg pos.le nonneg)
    · simpa only [T,nu,ite_false] using (fixedDeletedRay_count M ψ nt odd F P model q h w nu).1
  have lo (u : k) (out : ¬cut u) : ‖T u‖≤Q*(G*((2*E+6:ℕ)+3*Real.sqrt Q)) := by
    by_cases nu : u=0
    · simp only [T,nu,ite_true,norm_zero]; positivity
    simp only [T,nu,ite_false]
    have bound := fixedDeletedRay_curveBound M ψ nt odd F P divisor model q h w apart nu b (Y u) bq (lift u)
    have four : (4:k)≠0 := by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero (Ring.two_ne_zero odd) (Ring.two_ne_zero odd)
    have alt : dot (u • e+l) q-dot b (A *ᵥ Y u)/2≠0 ∨ -quad A (Y u)/4≠0 := by
      rcases eq_or_ne (dot (u • e+l) q-dot b (A *ᵥ Y u)/2) 0 with eq|ne
      · exact Or.inr (div_ne_zero (neg_ne_zero.mpr fun zero ↦ out ⟨eq,zero⟩) four)
      · exact Or.inl ne
    rw [lift,←normal] at alt
    specialize bound (by rcases alt with ha | hd; exact Or.inr (Or.inl ha); exact Or.inr (Or.inr (Or.inr (Or.inl hd))))
    exact bound.trans_eq (by dsimp only [Q,G]; ring)
  have normS : ‖S‖≤Q⁻¹^2*∑ u : k,‖T u‖ := by
    rw [show S=(Fintype.card k:ℂ)⁻¹^2*∑ u,T u from rfl,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _)
  have rare : ((univ.filter cut).card:ℝ)≤2 := by
    exact_mod_cast rayTangent_exceptionalScalars P q b y d l e (by simpa only [vy] using outside)
  have sum : (∑ u : k,‖T u‖)≤((univ.filter cut).card:ℝ)*(Q*(Q*G))+Q*(Q*(G*((2*E+6:ℕ)+3*Real.sqrt Q))) := by
    calc
      _ ≤ ∑ u : k, ((if cut u then (Q*(Q*G)) else 0)+Q*(G*((2*E+6:ℕ)+3*Real.sqrt Q))) := sum_le_sum fun u _ ↦ by
        by_cases on : cut u
        · rw [ite_eq_left on]; exact (hi u).trans (le_add_of_nonneg_right (by positivity))
        · simpa only [ite_eq_right on,zero_add] using lo u on
      _ = _ := by rw [sum_add_distrib,←sum_filter]; simp [Q,residueSize]
  apply normS.trans ((mul_le_mul_of_nonneg_left (sum.trans (add_le_add (mul_le_mul_of_nonneg_right rare (mul_nonneg pos.le (mul_nonneg pos.le nonneg))) (le_refl _))) (sq_nonneg _)).trans_eq ?_)
  push_cast
  field_simp
  ring

end DimensionGrowth.MaskedRay
