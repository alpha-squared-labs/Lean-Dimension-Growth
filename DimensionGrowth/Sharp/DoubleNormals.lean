/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DoubleClasses
public import DimensionGrowth.Sharp.ShortVectorIncidence
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import Mathlib.Tactic

/-! Reciprocal heights in the pencil of hyperplanes through S. The
additive constant in the projective line estimate is charged just once. -/
@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth.SharpDouble

theorem pencilCount (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ A > (0:ℝ), ∀ S : Submodule K (Vec K (m+3)), finrank K S = m+1 →
      ∀ R ≥ (1:ℝ), CardBound {W : Submodule K (Vec K (m+3)) |
        (S ≤ W ∧ finrank K W = m+2) ∧ planeHeight W ≤ R} (A*(1+R^2/planeHeight S)) := by
  obtain ⟨c,hc,normals⟩ := lineCount K (m+3)
  refine ⟨4*c,by positivity,?_⟩
  intro S dim R hr
  have dual := coordinateAnnihilator_rank S
  have bound := normals (coordinateAnnihilator S) (by omega) (2*R) (by linarith)
  rw [coordinateAnnihilator_height] at bound
  let ker (p : Point K (m+3)) := LinearMap.ker (dotProductEquiv K _ p.rep)
  have img : CardBound (ker '' atHeight (linearPoints (coordinateAnnihilator S)) (2*R))
      (c*(1+(2*R)^2/planeHeight S)) :=
    ⟨bound.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le bound.1)).trans bound.2⟩
  refine (img.subset ?_).weaken ?_
  · rintro W ⟨⟨sub,rank⟩,short⟩
    obtain ⟨a,na,eq,le⟩ := hyperplane_exists_normal W rank
    let p := Projectivization.mk K a na
    obtain ⟨s,e⟩ := Projectivization.exists_smul_eq_mk_rep K a na
    change (s:K) • a = p.rep at e
    refine ⟨p,⟨?_,?_⟩,?_⟩
    · apply (mem_coordinateAnnihilator _ _).mpr
      intro y hy
      have hit : a ⬝ᵥ y = 0 := show y ∈ LinearMap.ker (dotProductEquiv K _ a) from eq.symm ▸ (show y ∈ W from sub hy)
      rw [←e,smul_dotProduct,hit,smul_zero]
    · rw [Projectivization.mulHeight_mk]
      exact le.trans (by linarith)
    · rw [←eq]
      ext y
      change p.rep ⬝ᵥ y = 0 ↔ a ⬝ᵥ y = 0
      rw [←e,smul_dotProduct,smul_eq_mul,mul_eq_zero]
      simp [s.ne_zero]
  · simp only [div_eq_mul_inv]
    linarith

theorem pencilSum (K : Type) [Field K] [NumberField K] (m : ℕ) (D : ℝ) (hd : 1 ≤ D) :
    ∃ C > (0:ℝ), ∀ S : Submodule K (Vec K (m+3)), finrank K S = m+1 →
      ∀ B ≥ (1:ℝ), planeHeight S ≤ D*B →
      ∃ T : Finset (Submodule K (Vec K (m+3))),
        (∀ W, W ∈ T ↔ (S ≤ W ∧ finrank K W = m+2) ∧ planeHeight W ≤ B) ∧
        ∑ W ∈ T, planeHeight S * (1+B/planeHeight W) ≤ C*B^2 := by
  obtain ⟨A,ha,count⟩ := pencilCount K m
  have dp := zero_lt_one.trans_le hd
  refine ⟨4*A*D+16*A,by positivity,?_⟩
  intro S dim B bo height
  have bp := zero_lt_one.trans_le bo
  let J := planeHeight S
  have jo : 1 ≤ J := Height.one_le_mulHeight _
  have jp := zero_lt_one.trans_le jo
  let R := Real.sqrt J
  have ro : 1 ≤ R := Real.one_le_sqrt.mpr jo
  have sq : R^2 = J := Real.sq_sqrt jp.le
  let T := (count S dim B bo).1.toFinset
  have mem (W) : W ∈ T ↔ (S ≤ W ∧ finrank K W = m+2) ∧ planeHeight W ≤ B :=
    (count S dim B bo).1.mem_toFinset
  refine ⟨T,mem,?_⟩
  let low := T.filter fun W ↦ planeHeight W ≤ R
  let high := T.filter fun W ↦ ¬planeHeight W ≤ R
  have few : (low.card:ℝ) ≤ 2*A := by
    have upper := (count S dim R ro).subset (show (low:Set _) ⊆ _ from fun W hw ↦
      ⟨((mem W).mp (Finset.mem_filter.mp hw).1).1,(Finset.mem_filter.mp hw).2⟩)
    have n := upper.2
    rw [Set.ncard_coe_finset] at n
    exact n.trans_eq (by change A*(1+R^2/J) = _; rw [sq,div_self jp.ne']; ring)
  let X := {W : Submodule K (Vec K (m+3)) | (S ≤ W ∧ finrank K W = m+2) ∧ R < planeHeight W}
  have many (t : ℝ) (ht : 1 ≤ t) (_ : t ≤ B) :
      CardBound {W ∈ X | planeHeight W ≤ t} (2*A/J*t^(1+1:ℕ)) := by
    by_cases l : t ≤ R
    · have empty : {W ∈ X | planeHeight W ≤ t} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ h ↦ h.1.2.not_ge (h.2.trans l))
      rw [empty]
      exact ⟨Set.finite_empty,by simp; positivity⟩
    refine ((count S dim t ht).subset (show {W ∈ X | planeHeight W ≤ t} ⊆ _ from fun _ h ↦ ⟨h.1.1,h.2⟩)).weaken ?_
    have big : 1 ≤ t^2/J := (one_le_div jp).mpr
      (sq.symm.le.trans (pow_le_pow_left₀ (zero_le_one.trans ro) (le_of_not_ge l) _))
    exact (mul_le_mul_of_nonneg_left (add_le_add big le_rfl) ha.le).trans_eq (by dsimp [J]; ring)
  have tail := heightInitial 1 le_rfl (by positivity : 0 < 2*A/J) planeHeight
    (fun _ ↦ Height.one_le_mulHeight _) X B bo many high (by
      intro W hw
      obtain ⟨inT,no⟩ := Finset.mem_filter.mp hw
      exact ⟨⟨((mem W).mp inT).1,lt_of_not_ge no⟩,((mem W).mp inT).2⟩)
  have term (W) (hw : W ∈ T) : J*(1+B/planeHeight W) ≤ 2*J*B*(planeHeight W)⁻¹ := by
    have h : 1 ≤ B/planeHeight W := (one_le_div (Height.mulHeight_pos _)).mpr ((mem W).mp hw).2
    exact (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) jp.le).trans_eq (by ring)
  have all : ∑ W ∈ T, (planeHeight W)⁻¹ ≤ 2*A + 4*(2*A/J)*B^1 := by
    have eq : (∑ W ∈ low, (planeHeight W)⁻¹) + ∑ W ∈ high, (planeHeight W)⁻¹ =
        ∑ W ∈ T, (planeHeight W)⁻¹ := Finset.sum_filter_add_sum_filter_not .. 
    rw [←eq]
    refine add_le_add ?_ tail
    exact (Finset.sum_le_sum (s:=low) (g:=fun _ ↦ (1:ℝ)) (fun W _ ↦
      inv_le_one_of_one_le₀ (Height.one_le_mulHeight _))).trans (by simpa using few)
  refine (Finset.sum_le_sum term).trans ?_
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left all (by positivity : 0 ≤ 2*J*B)).trans ?_
  calc
    _ = 4*A*J*B + 16*A*B^2 := by field_simp;ring
    _ ≤ 4*A*(D*B)*B + 16*A*B^2 := by gcongr
    _ = _ := by ring

end DimensionGrowth.SharpDouble
