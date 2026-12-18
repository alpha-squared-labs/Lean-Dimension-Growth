/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalBounds
public import DimensionGrowth.Sharp.NormalPlanes
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Tactic

/-! Removing the two caps by the ambient line count and the plane parameter cover. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpNormal SharpCaps

theorem SharpNormal.capAbove (K : Type) [Field K] [NumberField K] (n k : ℕ) (u w : ℝ)
    (uw : k+1-u ≤ w*3) (kw : (k:ℝ) ≤ w*3) :
    ∃ a > (0:ℝ), ∀ F : Poly K n, ∀ B ≥ (1:ℝ), ∀ S ⊆ atHeight (hypersurface F) B,
      (∀ U : Submodule K (Vec K n), finrank K U = k+1 → (∀ x ∈ U, eval x F = 0) →
       planeHeight U ≤ B^u → ∀ x ∈ S, x ∉ linearPoints U) →
      cap F S (k+1) (cubeCap (a*B^w)) := by
  obtain ⟨c,hc,linear⟩ := linearSpacePoint_height_count K n k
  have cp := zero_lt_one.trans_le hc
  refine ⟨2*c,by positivity,?_⟩
  intro F B bo S sub no U dim van
  have bp := zero_lt_one.trans_le bo
  by_cases short : planeHeight U ≤ B^u
  · have empty : S ∩ linearPoints U = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun x h ↦ no U dim van short x h.1 h.2)
    rw [empty]
    exact ⟨Set.finite_empty,by simp; positivity⟩
  refine ((linear U dim B bo).subset ?_).weaken ?_
  · exact fun _ h ↦ ⟨h.2,(sub h.1).2⟩
  have left : B^k ≤ B^(w*3) := by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le bo kw
  have right : B^(k+1)/planeHeight U ≤ B^(w*3) := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (le_of_not_ge short)).trans ?_
    rw [←Real.rpow_natCast B (k+1),Nat.cast_succ,←Real.rpow_sub bp]
    exact Real.rpow_le_rpow_of_exponent_le bo uw
  rw [cubeCap,Real.sq_sqrt (by positivity),mul_pow,←Real.rpow_mul_natCast bp.le,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (add_le_add left right) cp.le).trans
    ((show c*(B^(w*3)+B^(w*3)) = 2*c*B^(w*3) by ring).trans_le
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by decide)) (by positivity)))

def Claim.cubicNormalFourfold : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C > (0:ℝ), ∀ F : Poly K 6, geoForm 3 F →
    5 ≤ effective (geometric F) → dimAtMost (singularCone (geometric F)) 3 → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) B) (C*B^4)

theorem Result.cubicNormalFourfold : Claim.cubicNormalFourfold := by
  intro K _ _
  obtain ⟨A,ha,lines⟩ := Result.sharpGrassmannBudget K 6 (by decide)
  obtain ⟨D,hd,planes⟩ := Result.cubicNormalPlanes K
  obtain ⟨C,hc,res⟩ := Result.cubicRegularFourfoldCapped K
  obtain ⟨a,hA,line⟩ := capAbove K 6 1 (2/5) (8/15) (by norm_num) (by norm_num)
  obtain ⟨b,hB,plane⟩ := capAbove K 6 2 (1/2) (5/6) (by norm_num) (by norm_num)
  refine ⟨2*A+D+C*(1+a+b+a^3),by positivity,?_⟩
  intro F geo rank sing B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let T := atHeight (hypersurface F) B
  let L := atHeight {p | ∃ U : Submodule K (Vec K 6), finrank K U = 2 ∧
      planeHeight U ≤ B^(2/5:ℝ) ∧ p ∈ linearPoints U} B
  let P := atHeight {p | ∃ U : Submodule K (Vec K 6), finrank K U = 3 ∧
      planeHeight U ≤ Real.sqrt B ∧ (∀ z ∈ baseSpace U, eval z (geometric F) = 0) ∧ p ∈ linearPoints U} B
  have lowL : CardBound L (2*A*B^4) := by
    refine (lines _ (Real.one_le_rpow bo (by norm_num : (0:ℝ) ≤ 2/5)) B hb).weaken ?_
    have f : (B^(2/5:ℝ))^6 ≤ B^4 := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_ofNat B 4]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    have g : B^2*(B^(2/5:ℝ))^(6-1:ℕ) = B^4 := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_two,←Real.rpow_add bp,←Real.rpow_ofNat B 4]
      norm_num
    rw [g]
    linarith only [mul_le_mul_of_nonneg_left f ha.le]
  have lowP : CardBound P (D*B^4) := planes _ (geo.1.map _) geo.2 rank sing B bo
  let S := T \ (L ∪ P)
  have sub : S ⊆ T := fun _ h ↦ h.1
  have cl := line F B bo S sub (fun U dim _ small x hx hit ↦
    hx.2 (Or.inl ⟨⟨U,dim,small,hit⟩,hx.1.2⟩))
  have cp := plane F B bo S sub (fun U dim van small x hx hit ↦
    hx.2 (Or.inr ⟨⟨U,dim,by rwa [Real.sqrt_eq_rpow],baseSpace_vanishesOn U F van,hit⟩,hx.1.2⟩))
  have reg : regular (geometric F) := ⟨by omega,sing⟩
  have main := res F geo reg B (a*B^(8/15:ℝ)) (b*B^(5/6:ℝ)) ((a*B^(8/15:ℝ))^3)
    hb (by positivity) (by positivity) (by positivity) le_rfl S sub cl cp
  refine (((lowL.union lowP).union main).subset ?_).weaken ?_
  · intro x hx
    by_cases h : x ∈ L ∪ P
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  · have f : B^(8/15:ℝ)*B^(86/25:ℝ) ≤ B^4 := by
      rw [←Real.rpow_add bp,←Real.rpow_ofNat B 4]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    have g : B^(5/6:ℝ)*B^(78/25:ℝ) ≤ B^4 := by
      rw [←Real.rpow_add bp,←Real.rpow_ofNat B 4]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    have j : (B^(8/15:ℝ))^3*B^(12/5:ℝ) = B^4 := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp,←Real.rpow_ofNat B 4]; norm_num
    rw [budget,model,Real.rpow_ofNat B 4,mul_pow a]
    linear_combination C*a*f + C*b*g + C*a^3*j

end DimensionGrowth
