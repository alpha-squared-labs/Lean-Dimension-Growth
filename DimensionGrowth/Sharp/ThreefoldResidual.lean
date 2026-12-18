/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.GoodSurface
public import DimensionGrowth.Sharp.ProperSurface
public import DimensionGrowth.Sharp.SmallDivisors
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import Mathlib.Tactic

/-! At height B one short normal suffices. Bad hyperplanes cost B³ in
total. Each good surface contributes B^(7/4) plus the long-line tail. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpQuartic

theorem firstNormalFive (K : Type) [Field K] [NumberField K] :
    ∃ E ≥ (1:ℝ), ∀ (q : Point K 5) (B : ℝ), 1 ≤ B → q.mulHeight ≤ B →
    ∃ U : Submodule K (Vec K 5), finrank K U = 4 ∧ planeHeight U ≤ E*B^(1/4:ℝ) ∧ q ∈ linearPoints U := by
  obtain ⟨c,_,through⟩ := shortSectionThroughPoint K 4 1 (by decide)
  let E := max 1 c
  have one : 1 ≤ E := le_max_left ..
  refine ⟨E,one,?_⟩
  intro q B bo small
  obtain ⟨U,inside,dim,short⟩ := through q.rep q.rep_ne_zero
  have hr : Height.mulHeight q.rep = q.mulHeight := by
    simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight q.mk_rep
  rw [pow_one,hr] at short
  refine ⟨U,Nat.add_right_cancel dim,?_,inside⟩
  have ep := zero_lt_one.trans_le one
  have bp := zero_lt_one.trans_le bo
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  rw [mul_pow,←Real.rpow_mul_natCast bp.le,show (1/4:ℝ)*↑(4:ℕ) = 1 by norm_num,Real.rpow_one]
  exact short.trans (mul_le_mul ((le_max_right 1 c).trans (le_self_pow₀ one (by decide))) small
    q.mulHeight_pos.le (by positivity))

def Claim.quarticThreefoldResidual : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ C > (0:ℝ), ∀ F : Poly K 5, geoForm 4 F → ∀ B ≥ (2:ℝ), ∀ D ≥ (1:ℝ),
      CardBound (atHeight (hypersurface F ∩ offShort F D) B)
        (C*(B^3+B^(13/4:ℝ)/Real.sqrt D))

theorem Result.quarticThreefoldResidual : Claim.quarticThreefoldResidual := by
  intro K _ _
  obtain ⟨E,hE,through⟩ := firstNormalFive K
  obtain ⟨a,ha,planes⟩ := Result.quarticSmallDivisors K 2
  obtain ⟨b,hb,bad⟩ := Result.sharpBadHyperplanes K 4 4 (by decide) (by decide)
  obtain ⟨c,hc,proper⟩ := properSurface K 4 (by decide)
  obtain ⟨f,hf,frames⟩ := Result.sharpFrameCount K 5 4
  obtain ⟨g,hg,good⟩ := goodSurface K 5
  have ep := zero_lt_one.trans_le hE
  refine ⟨a+b*E^3*c+f*E^5*g,by positivity,?_⟩
  intro F geo B hB D hD
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have dp := zero_lt_one.trans_le hD
  let R := E*B^(1/4:ℝ)
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le hE (Real.one_le_rpow bo (by norm_num))
  let T := {U : Submodule K (Vec K 5) | finrank K U = 4 ∧ planeHeight U ≤ R ∧ SharpPencil.bad F 4 U}
  let S := {U : Submodule K (Vec K 5) | finrank K U = 4 ∧ planeHeight U ≤ R ∧ ¬SharpPencil.bad F 4 U}
  have count : CardBound S (f*R^5) := (frames R hr).subset (fun _ h ↦ ⟨h.1,h.2.1⟩)
  let X (U : T) := atHeight ((hypersurface F ∩ linearPoints U.val) ∩ offPlanes F B) B
  let Y (U : S) := atHeight ((hypersurface F ∩ linearPoints U.val) ∩ offShort F D) B
  have bdX := cardBound_of_set_cover (bad F geo R hr) (⋃ i, X i) X
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ c*B^(2+1/4:ℝ))
    (fun i ↦ proper F geo.1 i.val i.property.1 (properHyperplane F geo (by decide) _ i.property.1) B hB)
  have bdY := cardBound_of_set_cover count (⋃ i, Y i) Y
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ g*(B^(7/4:ℝ)+B^2/Real.sqrt D))
    (fun i ↦ good F geo.1 i.val i.property.1 i.property.2.2 B hB D hD)
  refine ((((planes F geo B bo).union bdX).union bdY).subset ?_).weaken ?_
  · rintro q ⟨⟨van,skip⟩,ht⟩
    obtain ⟨U,dim,small,inside⟩ := through q B bo ht
    by_cases fail : SharpPencil.bad F 4 U
    · by_cases free : q ∈ offPlanes F B
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨U,dim,small,fail⟩,⟨⟨van,inside⟩,free⟩,ht⟩))
      change ¬ ∀ W : Submodule K (Vec K 5), finrank K W = 3 → (∀ x ∈ W, MvPolynomial.eval x F = 0) →
        planeHeight W ≤ B → q ∉ linearPoints W at free
      push Not at free
      obtain ⟨W,rank,zero,low,onW⟩ := free
      exact Or.inl (Or.inl ⟨⟨W,⟨rank,zero⟩,low.trans (le_self_pow₀ bo (by decide)),onW⟩,ht⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨U,dim,small,fail⟩,⟨⟨van,inside⟩,skip⟩,ht⟩)
  · have two : (B^(1/4:ℝ))^3*B^(2+1/4:ℝ) = B^3 := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp,←Real.rpow_ofNat B 3]
      norm_num
    have three : (B^(1/4:ℝ))^5*B^(7/4:ℝ) = B^3 := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp,←Real.rpow_ofNat B 3]
      norm_num
    have four : (B^(1/4:ℝ))^5*B^2 = B^(13/4:ℝ) := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_two B,←Real.rpow_add bp]
      norm_num
    dsimp only [R]
    rw [mul_pow,mul_pow]
    have pos : 0 ≤ (a+b*E^3*c)*(B^(13/4:ℝ)/Real.sqrt D) := by positivity
    apply le_trans (b := (a+b*E^3*c)*B^3 + f*E^5*g*(B^3+B^(13/4:ℝ)/Real.sqrt D))
    · apply le_of_eq
      rw [←four]
      linear_combination b*E^3*c*two + f*E^5*g*three
    · linarith

end DimensionGrowth
