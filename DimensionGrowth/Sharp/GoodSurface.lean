/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticPairs
public import DimensionGrowth.Sharp.BadHyperplanes
import Mathlib.Tactic

/-! Transfer the quartic surface estimate through an arbitrary three-space.
The short-line exception is measured only in ambient coordinates. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpQuartic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def offShort (F : Poly K n) (D : ℝ) : Set (Point K n) :=
  {p | ∀ V ∈ onLines F, planeHeight V ≤ D → p ∉ linearPoints V}

theorem goodSurface (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0:ℝ), ∀ F : Poly K n, F.IsHomogeneous 4 →
      ∀ U : Submodule K (Vec K n), finrank K U = 4 → ¬ SharpPencil.bad F 4 U →
      ∀ B ≥ (2:ℝ), ∀ D ≥ (1:ℝ),
      CardBound (atHeight ((hypersurface F ∩ linearPoints U) ∩ offShort F D) B)
        (C*(B^(7/4:ℝ)+B^2/Real.sqrt D)) := by
  obtain ⟨c,hc,basis⟩ := minimumFrame_sectionTransfer K n 4 (by decide)
  obtain ⟨_,_,a,ha,b,hb,slice⟩ := Result.quarticSlice K n
  let E := max 1 c
  have one : 1 ≤ E := le_max_left ..
  have ep := zero_lt_one.trans_le one
  refine ⟨(a+b)*E^(7/4:ℝ),by positivity,?_⟩
  intro F hom U dim good B hB D hD
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have dp := zero_lt_one.trans_le hD
  obtain ⟨w,_,transfer⟩ := basis U dim
  let L := frameEmbedding w
  have inj := frameEmbedding_injective w
  have im : L.range = U := by
    rw [show L = U.subtype.comp w.equivFun.symm.toLinearMap from rfl,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr w.equivFun.symm.surjective),
      Submodule.range_subtype]
  let G := linearPullback L F
  have geo : geoForm 4 G := Classical.byContradiction fun h ↦ good ⟨4,L,im,h⟩
  have hT := one_le_mul_of_one_le_of_one_le one bo
  obtain ⟨S,incl,_,off,long⟩ := slice G geo (E*B) (hB.trans (le_mul_of_one_le_left bp.le one))
  let Z := {q : Point K 4 | ∀ V ∈ S, q ∉ linearPoints V}
  have width : c*B/relMinimum U 1 ≤ E*B :=
    (div_le_self (by positivity) (relMinimum_one_le U le_rfl (by omega))).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) bp.le)
  have first : CardBound (atHeight (hypersurface G ∩ Z) (c*B/relMinimum U 1)) (a*(E*B)^(7/4:ℝ)) :=
    off.subset (fun _ h ↦ ⟨⟨h.1.1,h.2.trans width⟩,h.1.2⟩)
  have main := transfer F 4 hom Z B _ first
  have loose := long L inj B hB D hD
  refine ((main.union loose).subset ?_).weaken ?_
  · rintro q ⟨⟨⟨zero,inside⟩,skip⟩,ht⟩
    by_cases miss : framePoint w ⟨q,inside⟩ ∈ Z
    · exact Or.inl ⟨⟨zero,inside,miss⟩,ht⟩
    change ¬ ∀ V ∈ S, framePoint w ⟨q,inside⟩ ∉ linearPoints V at miss
    push Not at miss
    obtain ⟨V,hV,hit⟩ := miss
    have mem := (framePoint_mem_subspace w ⟨q,inside⟩ V).mp hit
    have line : V.map L ∈ onLines F := by
      refine ⟨(Submodule.equivMapOfInjective L inj V).finrank_eq.symm.trans (incl hV).1,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      exact (eval_linearPullback L v F).symm.trans ((incl hV).2 v hv)
    exact Or.inr ⟨⟨V,hV,lt_of_not_ge (fun le ↦ skip _ line le mem),mem⟩,ht⟩
  · have pow := Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (3/4:ℝ) ≤ 7/4)
    have mul : b ≤ (a+b)*E^(7/4:ℝ) := (le_add_of_nonneg_left ha.le).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow one (by norm_num)))
    calc
      _ ≤ a*(E*B)^(7/4:ℝ)+b*((E*B)^(7/4:ℝ)+B^2/Real.sqrt D) := by gcongr
      _ = (a+b)*E^(7/4:ℝ)*B^(7/4:ℝ)+b*(B^2/Real.sqrt D) := by
        rw [Real.mul_rpow ep.le bp.le]; ring
      _ ≤ _ := by rw [mul_add _ (B^(7/4:ℝ))]; gcongr

end DimensionGrowth.SharpQuartic
