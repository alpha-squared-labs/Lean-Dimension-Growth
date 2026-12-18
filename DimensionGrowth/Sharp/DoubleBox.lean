/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DoubleVertex
import Mathlib.Tactic

/-! Summation over the complete rational pencil in the original box. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpDouble

def Claim.cubicDoubleBox : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 2 ≤ m → ∀ D ≥ (1:ℝ),
    ∃ C > (0:ℝ), ∀ F : Poly K (m+3), geoForm 3 F → ∀ S : Submodule K (Vec K (m+3)),
      finrank K S = m+1 → (S:Set _) ⊆ singularCone F → ∀ B ≥ (1:ℝ), planeHeight S ≤ D*B →
      shortFree F (2^finrank ℚ K*B) → CardBound (zeroBox F B) (C*B^(m+1))

theorem Result.cubicDoubleBox : Claim.cubicDoubleBox := by
  intro K _ _ m hm D hd
  obtain ⟨A,hA,full⟩ := wideCost K m
  obtain ⟨C,hc,lower⟩ := lowCost K m (by omega) D hd
  obtain ⟨a,ha,upper⟩ := highCost K m hm D hd
  obtain ⟨b,hb,linear⟩ := rankCost K (m+3)
  refine ⟨b+A+C+a,by positivity,?_⟩
  intro F geo S dim sing B bo small free
  have one := linear S (m+1) dim.le 0 B bo
  have two := full F geo B bo
  have three := lower F geo S dim sing B bo small
  have four := upper F geo S dim sing B bo small free
  refine ((((one.union two).union three).union four).subset ?_).weaken (le_of_eq (by ring))
  intro x hx
  by_cases onS : x ∈ S
  · exact Or.inl (Or.inl (Or.inl ⟨by change x-0 ∈ S; rwa [sub_zero],hx.1⟩))
  by_cases paid : x ∈ wide F B
  · exact Or.inl (Or.inl (Or.inr paid))
  let W := (K ∙ x) ⊔ S
  have inc : x ∈ W := Submodule.mem_sup.mpr ⟨x,Submodule.mem_span_singleton_self _,0,S.zero_mem,add_zero _⟩
  have nx : x ≠ 0 := fun eq ↦ onS (eq ▸ S.zero_mem)
  have more : S < W := lt_of_le_of_ne le_sup_right (fun eq ↦ onS (eq.ge inc))
  have rank : finrank K W = m+2 := by
    have add := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ x) S
    rw [finrank_span_singleton nx] at add
    have lt := Submodule.finrank_lt_finrank_of_lt more
    have upper : finrank K W ≤ 1 + finrank K S := (Nat.le_add_right _ _).trans_eq add
    omega
  by_cases short : planeHeight W ≤ B
  · exact Or.inl (Or.inr ⟨W,more.le,rank,short,hx,inc,onS,paid⟩)
  · exact Or.inr ⟨hx,onS,W,more.le,rank,lt_of_not_ge short,inc⟩

theorem SharpDouble.longVertex (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 3 ≤ m) :
    ∃ R ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K (m+3), geoForm 3 F → singularCodim F 1 →
    5 ≤ effective F → ∀ B ≥ (1:ℝ), coeffHeight F ≤ B → shortFree F (R*B) →
      CardBound (zeroBox F B) (C*B^(m+1)) := by
  obtain ⟨E,he,det⟩ := Result.cubicDoubleSpace K (m+1)
  obtain ⟨A,ha,first⟩ := firstVector K (m+3)
  let R := max A ((2:ℝ)^finrank ℚ K)
  have ro : 1 ≤ R := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (le_max_right ..)
  obtain ⟨C,hc,box⟩ := Result.cubicDoubleBox K m (by omega) E he
  refine ⟨R,ro,C,hc,?_⟩
  intro F geo codim hi B bo coeff free
  have bp := zero_lt_one.trans_le bo
  obtain ⟨rank,S,dim,sing,_,_,joint⟩ := det F geo codim hi
  have v := vertexRank (coeKernel F)
  have nz : kernelSpace F ≠ ⊥ := by
    intro e
    rw [e,finrank_bot] at v;omega
  obtain ⟨w,hw,nw,hbox⟩ := first (kernelSpace F) nz
  have large : B ≤ planeHeight (kernelSpace F) := by
    by_contra! h
    have vp : 0 < planeHeight (kernelSpace F) := Height.mulHeight_pos _
    have le : A*planeHeight (kernelSpace F) ≤ R*B :=
      mul_le_mul (le_max_left ..) h.le vp.le (zero_le_one.trans ro)
    exact nw (free w ⟨(coeKernel F).le hw,hbox.1,fun i u ↦ (hbox.2 i u).trans le⟩)
  have small : planeHeight S ≤ E*B := by
    have ep := zero_lt_one.trans_le he
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    apply le_of_mul_le_mul_right _ bp
    refine (mul_le_mul_of_nonneg_left large (sq_nonneg (planeHeight S))).trans (joint.trans ?_)
    calc
      _ ≤ E^2*B^3 := mul_le_mul (le_self_pow₀ he (by decide))
        (pow_le_pow_left₀ (Height.mulHeight_pos _).le coeff _) (pow_nonneg (Height.mulHeight_pos _).le _) (sq_nonneg _)
      _ = _ := by ring
  exact box F geo S dim sing B bo small (fun w h ↦ free w ⟨h.1,h.2.1,fun i u ↦
    (h.2.2 i u).trans (mul_le_mul_of_nonneg_right (le_max_right ..) bp.le)⟩)

end DimensionGrowth
