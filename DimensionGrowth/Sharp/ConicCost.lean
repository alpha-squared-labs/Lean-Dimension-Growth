/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicDichotomy
public import DimensionGrowth.Sharp.SurfaceOffLines
import Mathlib.Tactic

/-! Charge small planes to a single union of plane sections. This also
accounts for the residual curve in each of these planes. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpQuartic

def Claim.quarticConicCost : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C > (0:ℝ),
    ∀ F : Poly K 4, geoForm 4 F → ∀ B ≥ (2:ℝ), ∀ Z : SurfaceCurveCover F B,
    CardBound {p ∈ atHeight (hypersurface F) B | p ∈ offFlats 1 F B ∧
      ∃ i, Z.degree i = 2 ∧
      finrank K (Submodule.span K (Projectivization.rep '' idealPoints (Z.curve i))) = 3 ∧
      p ∈ idealPoints (Z.curve i)}
      (C*(B^(17/10:ℝ)+Z.size*B^(19/20:ℝ)))

theorem Result.quarticConicCost : Claim.quarticConicCost := by
  intro K _ _
  obtain ⟨A,ha,c,hc,split⟩ := Result.sharpConicDichotomy K
  obtain ⟨h,hh,spaces⟩ := Result.sharpFrameCount K 4 3
  obtain ⟨m,hm,sectionCost⟩ := properSection K 3 1 (by decide) 4 (by decide) le_rfl
    (1/100) (by norm_num) (fun d hd _ ↦ ((Result.sharpBase K 3 d hd).monoFamily
      (by intro r hr; omega)).raiseExponent (by norm_num))
  have ap := zero_lt_one.trans_le ha
  refine ⟨h*A^4*m+c,by positivity,?_⟩
  intro F geo B hb Z
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := A*B^(33/200:ℝ)
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow bo (by norm_num))
  let P := {U : Submodule K (Vec K 4) | finrank K U = 3 ∧ planeHeight U ≤ R}
  let V (U : P) := atHeight ((hypersurface F ∩ linearPoints U.val) ∩ offFlats 1 F B) B
  have low := cardBound_of_set_cover (spaces R hr) (⋃ U, V U) V
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ m*B^((↑(1:ℕ):ℝ)+1/100))
    (fun U ↦ sectionCost F geo.1 U.val U.property.1
      (properHyperplane F geo (by decide) U.val U.property.1) B hb)
  have price : h*R^4 * (m*B^((↑(1:ℕ):ℝ)+1/100)) ≤ h*A^4*m*B^(17/10:ℝ) := by
    have exp : (B^(33/200:ℝ))^4*B^((↑(1:ℕ):ℝ)+1/100) ≤ B^(17/10:ℝ) := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    exact (le_of_eq (by unfold R; ring)).trans
      (mul_le_mul_of_nonneg_left exp (by positivity : 0 ≤ h*A^4*m))
  let X (i : Fin Z.size) := atHeight (idealPoints (Z.curve i)) B
  let Y (i : Fin Z.size) := if CardBound (X i) (c*B^(19/20:ℝ)) then X i else ∅
  have per (i) : CardBound (Y i) (c*B^(19/20:ℝ)) := by
    unfold Y
    split_ifs with cost
    · exact cost
    · exact ⟨Set.finite_empty,by simp; positivity⟩
  have high := cardBound_of_finite_cover (⋃ i, Y i) Y (fun _ h ↦ Set.mem_iUnion.mp h) per
  refine (((low.weaken price).union high).subset ?_).weaken ?_
  · rintro p ⟨hp,off,i,d,rank,mem⟩
    rcases split _ (Z.prime i) (d ▸ Z.dimDegree i) rank B hb with ⟨U,r,s,sub⟩|cost
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨U,r,s⟩,⟨⟨hp.1,sub mem⟩,off⟩,hp.2⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,by unfold Y; rw [ite_eq_left cost]; exact ⟨mem,hp.2⟩⟩)
  · rw [Fintype.card_fin,add_mul,mul_add,mul_add c]
    linarith only [show 0 ≤ h*A^4*m*(Z.size*B^(19/20:ℝ)) by positivity,
      show 0 ≤ c*B^(17/10:ℝ) by positivity]

end DimensionGrowth
