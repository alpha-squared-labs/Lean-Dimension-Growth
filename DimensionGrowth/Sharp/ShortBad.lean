/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionGoodPoints
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannCharts
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

public import DimensionGrowth.Sharp.ShortScale
import Mathlib.Tactic

/-! The codimension-two section contribution after removing ambient
lines of height at most the square root of B. Adapted from ShortSectionBadPoints. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpSections
open SharpCaps

theorem perSection (K : Type) [Field K] [NumberField K] (m : ℕ) {A a : ℝ}
    (hA : 1 ≤ A) (ha : 0 < a) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)), geoForm 3 F → ∀ (B R : ℝ), 2 ≤ B → R ≤ A*B^(4/5:ℝ) →
    ∀ T ⊆ atHeight (hypersurface F) B, cap F T 2 (cubeCap (a*B^(1/2:ℝ))) →
    ∀ U ∈ properSectionsAtMost F R, CardBound (T ∩ linearPoints U)
      (C*B^(-(1/40:ℝ))*(B/relMinimum U 1)^2) := by
  obtain ⟨g,hg,surf⟩ := Result.cubicCappedSurface K
  obtain ⟨c,hc,basis⟩ := scaled K m hA
  refine ⟨g*(1+2*a)*c^2,by positivity,?_⟩
  intro F geo B R hb hr T sub cl U mem
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨lower,w,ht⟩ := basis B bo U mem.1 (mem.2.1.trans hr)
  have int := properSection_geoForm_in_basis F mem.1 mem.2.2 w
  refine frameBound bp hc F geo T sub cl U mem.1 (by decide) w int ht ?_
  intro G gi V inc cv
  have one := Real.one_le_rpow bo (by norm_num : (0:ℝ) ≤ 4/5)
  have large : 2 ≤ c*B/relMinimum U 1 := by linarith
  have lim := saving bo (show B^(4/5:ℝ) ≤ c*B/relMinimum U 1 by linarith) ha
  have ap : 0 < a*B^(1/2:ℝ) := by positivity
  exact (surf G gi _ _ _ large ap ap V inc cv cv).weaken
    ((mul_le_mul_of_nonneg_left lim hg.le).trans_eq (by ring))

theorem badSections
    (K : Type) [Field K] [NumberField K] (m s b : ℕ) (dim : 4+s=m+1) (hs : 0 < s)
    {A a : ℝ} (hA : 1 ≤ A) (ha : 0 < a) : ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ),
      geoForm 3 F → 2 ≤ B → 1 ≤ R → R ≤ A*B^(4/5:ℝ) →
      ∀ T ⊆ atHeight (hypersurface F) B, cap F T 2 (cubeCap (a*B^(1/2:ℝ))) → ∀ S : Set (Submodule K (Vec K (m+1))),
      S ⊆ properSectionsAtMost F R → sectionChartCover (s := s) b S →
      CardBound {x ∈ T | ∃ U ∈ S, x ∈ linearPoints U} (C*(R^((m:ℝ)+1/40)*B^(2-1/40:ℝ))) := by
  classical
  obtain ⟨c,hc,points⟩ := perSection K m hA ha
  obtain ⟨g,hg,frames⟩ := grassmannChart_count K b 3 s m dim
  let η : ℝ := 1/40
  have hη : 0 < η := by norm_num [η]
  obtain ⟨M,hM,cover⟩ := shortSubspace_minimumWidthCover K (m+1) 4 (by decide) η hη
  let a := 16*g*c*M^m
  have pa : 0 < a := by dsimp only [a]; positivity
  refine ⟨M*a,by positivity,?_⟩
  intro F B R hom hB hR upper T sub cl S proper charts
  have pb : 0 < B := by linarith
  have pr := zero_lt_one.trans_le hR
  obtain ⟨t,L,levels,widths,bins⟩ := cover R hR
  choose Z compl codim inc using charts
  let part (j : Fin t) := {U ∈ S | ∀ i, L j i ≤ 4*relMinimum U (i.val+1) ∧ 2*relMinimum U (i.val+1) ≤ L j i}
  let X (j : Fin t) := {x ∈ T | ∃ U ∈ part j, x ∈ linearPoints U}
  have per (j : Fin t) : CardBound (X j) (a*R^m*B^(-η)*B^2) := by
    let J := L j 0
    let P := ∏ i, L j i
    have pj := zero_lt_one.trans_le ((widths j).1 0)
    have pJ : 0 < J := pj
    have pP : 0 ≤ P := Finset.prod_nonneg (fun i _ ↦ zero_le_one.trans ((widths j).1 i))
    have indices := frames (part j) Z 2 (L j) (by omega) ((widths j).1 0) (widths j).2.1
      (fun e ↦ ⟨compl e,codim e⟩)
      (fun U h ↦ frame_of_minimumWidths U (proper h.1).1 (L j) (fun i ↦ (h.2 i).2))
      (fun z _ mem e hp ↦ inc e _ mem.1 _ (baseSpace_eq_chartSection e z hp))
    have count : CardBound (part j) (g*P^m*J^2) := indices.weaken (by dsimp only [J,P]; field_simp; ring_nf; rfl)
    let pts (U : part j) := T ∩ linearPoints U.val
    have each (U : part j) : CardBound (pts U) (c*B^(-η)*(4*B/J)^2) := by
      have member := proper U.property.1
      have pm := zero_lt_one.trans_le (relMinimum_one_le U.val (by decide : 1 ≤ 1) (by have := member.1; omega))
      have first : J ≤ 4*relMinimum U.val 1 := (U.property.2 0).1
      have le : B/relMinimum U.val 1 ≤ 4*B/J := (div_le_div_iff₀ pm pj).mpr
        ((mul_le_mul_of_nonneg_left first pb.le).trans_eq (by ring))
      apply (points F hom B R hB upper T sub cl U.val member).weaken
      gcongr
    apply (cardBound_of_set_cover count (X j) pts ?_ (by positivity) each).weaken
    · calc
        _ = 16*g*c*(P^m)*B^(-η)*B^2 := by field_simp [pJ.ne']; ring
        _ ≤ 16*g*c*((M*R)^m)*B^(-η)*B^2 := by gcongr; exact (widths j).2.2
        _ = _ := by dsimp only [a]; rw [mul_pow]; ring
    · rintro x ⟨hx,U,mem,onU⟩
      exact ⟨⟨U,mem⟩,hx,onU⟩
  apply (cardBound_of_finite_cover _ X ?_ per).weaken
  · rw [Fintype.card_fin]
    calc
      _ ≤ (M*R^η)*(a*R^m*B^(-η)*B^2) := mul_le_mul_of_nonneg_right levels (by positivity)
      _ = _ := by
        rw [Real.rpow_add pr (m:ℝ),Real.rpow_natCast,sub_eq_add_neg (2:ℝ),Real.rpow_add pb 2,Real.rpow_two]
        unfold η
        ring
  · rintro x ⟨onF,U,mem,onU⟩
    obtain ⟨j,range⟩ := bins U (proper mem).1 (proper mem).2.1
    exact ⟨j,onF,U,⟨mem,range⟩,onU⟩

end DimensionGrowth.SharpSections
