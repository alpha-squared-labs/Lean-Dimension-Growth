/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicFamilySum
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionHigherCurves
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import Mathlib.Tactic

/-! The cover may repeat an irreducible component. The conic count uses
the set of its distinct geometric zero loci. Only the lines in the
actual cover are retained. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpConic

def Claim.sharpSurfaceFamilyCut : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (β A η : ℝ), 1/4 < β → 0 < A → 0 < η →
    ∃ C > (0:ℝ), ∀ (δ : ℕ) (F : Poly K 4), 2 ≤ δ → geoForm δ F → familyBound F β A →
    ∀ B ≥ (2:ℝ), ∀ Z : SurfaceCurveCover F B, ∀ u ≥ (1:ℕ), (∑ i, Z.degree i) ≤ u →
    ∃ T : Finset (Submodule K (Vec K 4)), ↑T ⊆ surfaceLines F ∧ T.card ≤ u ∧
      CardBound {p ∈ atHeight (hypersurface F) B | ∀ U ∈ T, p ∉ linearPoints U}
        ((δ+C)*B^η*((u:ℝ)^2+B^(4/3:ℝ)+B*(u:ℝ)^(1-1/(4*β))))

set_option maxHeartbeats 600000 in
theorem Result.sharpSurfaceFamilyCut : Claim.sharpSurfaceFamilyCut := by
  intro K _ _ β A η hb ha hη
  obtain ⟨a,pa,conic⟩ := sharpConicCollection K β A η hb ha hη
  obtain ⟨b,pb,higher⟩ := cubicCut_higherDegreePoints_of_curves projectiveCurvePointBounds_proved K hη
  obtain ⟨c,hc,plane⟩ := sharpConicPlane K
  refine ⟨a+b,by positivity,?_⟩
  intro δ F hd geo family B big Z u hu budget
  have bp : 0 < B := by linarith
  have ho : (1:ℝ) ≤ u := by exact_mod_cast hu
  have up := zero_lt_one.trans_le ho
  have width : Z.size ≤ u := by
    have h := Z.size_le_degreeSum
    rw [←Nat.cast_sum] at h
    exact (Nat.cast_le.mp h).trans budget
  let U (i : Fin Z.size) := Submodule.span K (Projectivization.rep '' idealPoints (Z.curve i))
  let active := Finset.univ.filter fun i ↦ U i ∈ surfaceLines F
  let T := active.image U
  have inside : ↑T ⊆ surfaceLines F := by
    intro W h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  have card : T.card ≤ u := Finset.card_image_le.trans ((Finset.card_le_univ active).trans
    ((Fintype.card_fin _).le.trans width))
  let V (i : Fin Z.size) :=
    if finrank K (U i) ≤ 2 ∧ U i∉surfaceLines F then idealPoints (Z.curve i) else ∅
  have few (i) : CardBound (V i) (δ:ℝ) := by
    unfold V
    split_ifs with h
    · exact (surfaceLine_properIntersection F geo.1 (by omega) _ h.1 h.2).subset
        (fun p hp ↦ ⟨hp _ (Z.containsForm i),Submodule.subset_span ⟨p,hp,rfl⟩⟩)
    · exact ⟨Set.finite_empty,by simp⟩
  have small := cardBound_of_finite_cover (⋃ i,V i) V (fun _ h ↦ Set.mem_iUnion.mp h) few
  let Q (i : Fin Z.size) := zeroLocus (Alg K) (Z.curve i)
  let chosen := Finset.univ.filter fun i ↦ Z.degree i = 2 ∧ finrank K (U i) = 3
  let S := chosen.image Q
  have num : (S.card:ℝ) ≤ u := Nat.cast_le.mpr (Finset.card_image_le.trans
    ((Finset.card_le_univ chosen).trans ((Fintype.card_fin _).le.trans width)))
  have smooth := conic F family B big S (by
    intro W hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨deg,rk⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨_,Ψ,_,_,model,chow,_⟩ := plane _ (Z.prime i) (deg ▸ Z.dimDegree i) rk
    refine ⟨model,?_,Ψ,chow⟩
    intro x hx
    rw [geometric,eval_map]
    exact hx _ (Z.containsForm i)) u ho num
  have high := higher B big u Z.size Z.curve Z.degree (by omega) Z.prime Z.dimDegree
  refine ⟨T,inside,card,((small.union smooth).union high |>.subset ?_).weaken ?_⟩
  · rintro x ⟨h,away⟩
    obtain ⟨i,mem⟩ := Z.covers x h
    by_cases large : 3 ≤ Z.degree i
    · exact Or.inr ⟨⟨i,large,mem⟩,h.2⟩
    have no : U i ∉ surfaceLines F := fun hv ↦ away _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hv⟩)) (Submodule.subset_span ⟨x,mem,rfl⟩)
    by_cases tiny : finrank K (U i) ≤ 2
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,by simpa [V,tiny,no] using mem⟩))
    have rank := curve_rationalSpan_rank _ (Z.prime i) (Z.dimDegree i)
    change finrank K (U i) ≤ _ at rank
    have hi : i ∈ chosen := Finset.mem_filter.mpr ⟨Finset.mem_univ i,by omega⟩
    refine Or.inl (Or.inr ⟨⟨Q i,Finset.mem_image_of_mem _ hi,?_⟩,h.2⟩)
    intro g hg
    let ι := algebraMap K (Alg K)
    have eq : eval₂Hom (RingHom.id K) x.rep g = 0 := mem g hg
    have lift := congrArg ι eq
    rw [map_eval₂Hom,RingHom.comp_id,map_zero] at lift
    exact lift
  · rw [Fintype.card_fin]
    let Y := (u:ℝ)^2+B^(4/3:ℝ)+B*(u:ℝ)^(1-1/(4*β))
    have first : (u:ℝ) ≤ (u:ℝ)^2 := le_self_pow₀ ho (by decide)
    have gain : 1 ≤ B^η := Real.one_le_rpow (by linarith) hη.le
    have q1 : (Z.size:ℝ)*δ ≤ δ*B^η*Y := by
      have le : (Z.size:ℝ) ≤ Y := (Nat.cast_le.mpr width).trans
        (first.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))))
      rw [mul_comm (Z.size:ℝ)]
      exact mul_le_mul (le_mul_of_one_le_right (by positivity) gain) le (by positivity) (by positivity)
    have q2 : (u:ℝ)+B*(u:ℝ)^(1-1/(4*β)) ≤ Y := add_le_add
      (first.trans (le_add_of_nonneg_right (by positivity))) le_rfl
    have q3 : (u:ℝ)^2+B^(4/3:ℝ) ≤ Y := le_add_of_nonneg_right (by positivity)
    exact (add_le_add (add_le_add q1 (mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ a*B^η)))
      (mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ b*B^η))).trans_eq (by unfold Y; ring)

end DimensionGrowth
