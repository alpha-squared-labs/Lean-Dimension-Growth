/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.SurfaceCut
public import DimensionGrowth.Sharp.SurfaceLines
import Mathlib.Tactic

/-! Count all points not lying on the actual lines selected by the cover.
The fixed-degree conic estimate is used at the endpoint. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def Claim.sharpSurfaceOffLines : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (δ : ℕ), 4 ≤ δ →
    ∃ M > (0:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm δ F → ∀ B ≥ (2:ℝ),
      ∃ T : Finset (Submodule K (Vec K 4)), ↑T ⊆ surfaceLines F ∧
        (T.card:ℝ) ≤ M*B^(3/4:ℝ) ∧
        CardBound {p ∈ atHeight (hypersurface F) B | ∀ U ∈ T, p ∉ linearPoints U} (C*B^(7/4:ℝ))

theorem surfaceLineCover (K : Type) [Field K] [NumberField K] (δ : ℕ) (degree : 3 ≤ δ) (σ : ℝ) (slope : 3 ≤ σ*(2*((δ:ℝ)^(1/2:ℝ))))
    (upper : σ ≤ 87/100) :
    ∃ M > (0:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm δ F → ∀ B ≥ (2:ℝ),
      ∃ T : Finset (Submodule K (Vec K 4)), ↑T ⊆ surfaceLines F ∧
        (T.card:ℝ) ≤ M*B^(σ:ℝ) ∧
        CardBound {p ∈ atHeight (hypersurface F) B | ∀ U ∈ T, p ∉ linearPoints U} (C*B^(σ+1:ℝ)) := by
  obtain ⟨M,mPos,cover⟩ := SharpSurface.curveCover K δ degree σ slope
  obtain ⟨A,aPos,higher⟩ := SharpSurface.higherCurves projectiveCurvePointBounds_proved K M mPos σ upper
  obtain ⟨D,dPos,conics⟩ := fixedDegreeProjectiveCurve_count K 3 2 (by decide)
  have dp : 0 < (δ:ℝ) := by exact_mod_cast (show 0 < δ by omega)
  refine ⟨M,mPos,δ*M+M*D+A,by positivity,?_⟩
  intro F geo B big
  have bOne : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bOne
  obtain ⟨Z,total⟩ := cover F geo B big
  have size := Z.size_le_degreeSum.trans total
  let U (i : Fin Z.size) := Submodule.span K (Projectivization.rep '' idealPoints (Z.curve i))
  let active := Finset.univ.filter fun i ↦ Z.degree i=1 ∧ U i∈surfaceLines F
  let T := active.image U
  have incl : ↑T ⊆ surfaceLines F := by
    rintro W hW
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hW
    exact (Finset.mem_filter.mp mem).2.2
  have tSize : T.card ≤ Z.size := (Finset.card_image_le.trans (Finset.card_le_univ active)).trans_eq (Fintype.card_fin _)
  refine ⟨T,incl,(Nat.cast_le.mpr tSize).trans size,?_⟩
  let V (i : Fin Z.size) := if Z.degree i=1 ∧ U i∉surfaceLines F then idealPoints (Z.curve i) else ∅
  have few (i) : CardBound (V i) (δ:ℝ) := by
    dsimp only [V]
    split_ifs with h
    · have rank := curve_rationalSpan_rank _ (Z.prime i) (show DimDegree (Z.curve i) 1 1 from h.1 ▸ Z.dimDegree i)
      exact (surfaceLine_properIntersection F geo.1 (by omega) _ rank h.2).subset
        (fun p hp ↦ ⟨hp _ (Z.containsForm i),Submodule.subset_span ⟨p,hp,rfl⟩⟩)
    · exact ⟨Set.finite_empty,by simp⟩
  have tiny := cardBound_of_finite_cover (⋃ i,V i) V (fun _ h ↦ Set.mem_iUnion.mp h) few
  have tinyBudget : (Fintype.card (Fin Z.size):ℝ)*δ ≤ (δ*M)*B^(σ+1:ℝ) := by
    rw [Fintype.card_fin]
    apply (mul_le_mul_of_nonneg_right size dp.le).trans
    calc
      _ = (δ*M)*B^(σ:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bOne (by linarith))
        (mul_nonneg dp.le mPos.le)
  let W (i : Fin Z.size) := if Z.degree i=2 then atHeight (idealPoints (Z.curve i)) B else ∅
  have two (i) : CardBound (W i) (D*B) := by
    dsimp only [W]
    split_ifs with h
    · have bound := conics _ (Z.prime i) (show DimDegree (Z.curve i) 1 2 from h ▸ Z.dimDegree i) B big
      simpa using bound
    · exact ⟨Set.finite_empty,by simp; positivity⟩
  have conicSet := cardBound_of_finite_cover (⋃ i,W i) W (fun _ h ↦ Set.mem_iUnion.mp h) two
  have conicBudget : (Fintype.card (Fin Z.size):ℝ)*(D*B) ≤ M*D*B^(σ+1:ℝ) := by
    rw [Fintype.card_fin]
    apply (mul_le_mul_of_nonneg_right size (mul_nonneg dPos.le bp.le)).trans_eq
    rw [Real.rpow_add_one bp.ne']
    ring
  have allPts := ((tiny.weaken tinyBudget).union (conicSet.weaken conicBudget)).union (higher F B big Z total)
  refine (allPts.subset ?_).weaken (le_of_eq (by ring))
  rintro p ⟨hp,avoid⟩
  obtain ⟨i,mem⟩ := Z.covers p hp
  by_cases largeDeg : 3 ≤ Z.degree i
  · exact Or.inr ⟨⟨i,largeDeg,mem⟩,hp.2⟩
  by_cases conic : Z.degree i=2
  · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i,by simpa [W,conic] using
      (show p ∈ atHeight (idealPoints (Z.curve i)) B from ⟨mem,hp.2⟩)⟩))
  have one : Z.degree i=1 := by have := Z.positive i; omega
  by_cases line : U i∈surfaceLines F
  · have chosen : U i∈T := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,one,line⟩)
    exact (avoid _ chosen (Submodule.subset_span ⟨p,mem,rfl⟩)).elim
  · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,by simpa [V,one,line] using mem⟩))

theorem Result.sharpSurfaceOffLines : Claim.sharpSurfaceOffLines := by
  intro K _ _ δ hd
  have root : 2 ≤ (δ:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact_mod_cast hd)
  rw [show (7/4:ℝ) = 3/4+1 by norm_num]
  exact surfaceLineCover K δ (by omega) (3/4) (by linarith) (by norm_num)

def Claim.cubicSurfaceCover : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ M > (0:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm 3 F → ∀ B ≥ (2:ℝ),
      ∃ T : Finset (Submodule K (Vec K 4)), ↑T ⊆ surfaceLines F ∧
        (T.card:ℝ) ≤ M*B^(8661/10000:ℝ) ∧
        CardBound {p ∈ atHeight (hypersurface F) B | ∀ U ∈ T, p ∉ linearPoints U} (C*B^(18661/10000:ℝ))

theorem Result.cubicSurfaceCover : Claim.cubicSurfaceCover := by
  intro K _ _
  rw [show (18661/10000:ℝ) = 8661/10000+1 by norm_num]
  apply surfaceLineCover K 3 le_rfl _ _ (by norm_num)
  rw [←Real.sqrt_eq_rpow]
  have h : (1732/1000:ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  push_cast
  linarith

end DimensionGrowth
