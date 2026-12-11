/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels

/-! The finite transform of the masked centered indicator, on both
endpoints and in the original displacement and frequency coordinates. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] {n : ℕ}

/-- The finite real weight in arithmetic differencing realizes the same
masked indicator used in the complex Fourier transform. -/
theorem centered_ofReal_re (F : Poly k n) (S : Set (Vec k n)) (x : Vec k n) :
    ((centered F S x).re:ℂ) = centered F S x := by
  let g : ℝ := if x ∈ S then (if eval x F = 0 then 1 else 0) - (Fintype.card k : ℝ)⁻¹ else 0
  have realValue : centered F S x = (g:ℂ) := by
    by_cases on : x ∈ S <;> by_cases zero : eval x F = 0 <;> simp [centered,g,on,zero]
  rw [realValue,Complex.ofReal_re]

private theorem centered_point_scalars (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (F : Poly k n) (S : Set (Vec k n)) (x : Vec k n) (hx : x ∈ S) :
    centered F S x = (Fintype.card k : ℂ)⁻¹ *
      ∑ a : k, if a = 0 then 0 else ψ (a*eval x F) := by
  classical
  let q := (Fintype.card k : ℂ)
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have split : (∑ a : k, if a=0 then 0 else ψ (a*eval x F)) + 1 =
      ∑ a : k, ψ (a*eval x F) := by
    rw [←show (∑ a : k, if a=0 then ψ (a*eval x F) else 0)=1 by simp,
      ←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by by_cases z : a=0 <;> simp [z]
  have orth := AddChar.sum_mulShift (R':=ℂ) (eval x F) (AddChar.IsPrimitive.of_ne_one hψ)
  rw [orth] at split
  by_cases val : eval x F=0
  · change _ = q⁻¹ * _
    rw [eq_sub_of_add_eq split]
    simp [centered,hx,val,q,hq,mul_sub]
  · change _ = q⁻¹ * _
    rw [eq_sub_of_add_eq split]
    simp [centered,hx,val,q]

/-- Centering removes the zero scalar at each endpoint, with the original
factor q⁻² and the same two endpoint restrictions in the complete sum. -/
theorem centeredCorrelation_scalarPiece (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (F : Poly k n) (S : Set (Vec k n)) (h l : Vec k n) :
    correlationFT ψ (centered F S) h l =
      scalarPiece ψ F S (fun _ _ b r ↦ b ≠ 0 ∧ r ≠ 0) h l := by
  classical
  let W (x : Vec k n) (b r : k) := if appendMask S h x ∧ (b ≠ 0 ∧ r ≠ 0) then
    ψ (b*eval x F + r*eval (x+h) F + dot l x) else 0
  let q := (Fintype.card k : ℂ)
  have point (x : Vec k n) : centered F S (x+h)*centered F S x*ψ (dot l x) =
      q⁻¹^2*∑ b : k, ∑ r : k, W x b r := by
    by_cases first : x∈S
    · by_cases second : x+h∈S
      · rw [centered_point_scalars ψ hψ F S (x+h) second,centered_point_scalars ψ hψ F S x first]
        let f (a : k) := if a=0 then 0 else ψ (a*eval x F)
        let g (a : k) := if a=0 then 0 else ψ (a*eval (x+h) F)
        change (q⁻¹*∑ r, g r)*(q⁻¹*∑ b, f b)*ψ (dot l x)=_
        rw [show (q⁻¹*∑ r, g r)*(q⁻¹*∑ b, f b)*ψ (dot l x) =
          q⁻¹^2*((∑ b, f b)*(∑ r, g r)*ψ (dot l x)) by ring]
        apply congrArg (fun z : ℂ ↦ q⁻¹^2*z)
        rw [Finset.sum_mul_sum]
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases nb : b=0 <;> by_cases nr : r=0 <;>
          simp [f,g,W,appendMask,first,second,nb,nr,AddChar.map_add_eq_mul]
      · simp [centered,second,W,appendMask,q]
    · simp [centered,first,W,appendMask,q]
  simp only [correlationFT,singleFT,scalarPiece,phaseSum,Set.mem_ofPred_eq,point]
  change (∑ x : Vec k n, q⁻¹^2*∑ b : k, ∑ r : k, W x b r) =
    q⁻¹^2*∑ b : k, ∑ r : k, ∑ x, W x b r
  rw [←Finset.mul_sum,Finset.sum_comm (f:=fun x b ↦ ∑ r : k, W x b r)]
  exact congrArg _ (Finset.sum_congr rfl (fun b _ ↦ Finset.sum_comm))

/-- The two pieces used in the quadric-span count in effective rank at least ten exhaust the
original centered correlation transform for every endpoint mask and every frequency. -/
theorem centeredCorrelation_scalarSplit (ψ : AddChar k ℂ) (hψ : ψ ≠ 1)
    (F : Poly k n) (S : Set (Vec k n)) (h l : Vec k n) :
    correlationFT ψ (centered F S) h l =
      scalarPiece ψ F S (fun _ _ a r ↦ a*r*(a+r) ≠ 0) h l +
        scalarPiece ψ F S (fun _ _ a r ↦ r ≠ 0 ∧ a = -r) h l := by
  classical
  rw [centeredCorrelation_scalarPiece ψ hψ,scalarPiece,scalarPiece,scalarPiece,←mul_add,
    ←Finset.sum_add_distrib]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [phaseSum,Set.mem_ofPred_eq,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases ok : appendMask S h x <;> by_cases za : a=0 <;> by_cases zr : r=0 <;>
    by_cases opp : a = -r <;> simp_all [mul_eq_zero,add_eq_zero_iff_eq_neg]

end DimensionGrowth
