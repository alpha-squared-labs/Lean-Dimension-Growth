/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceCurveCover
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceConicCount

/-! The local surface estimate for the cubic fourfold count from the arithmetic inputs,
the geometric line count and the plane conics of the auxiliary cover. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- The rank-three degree-two case has three independent rational
directions. It either has boundedly many points away from the surface
lines, or these points belong to a smooth K-conic with a Chow form. -/
def cubicSurfaceConicGeometry : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : Poly K 4), geoForm 3 F →
    ∀ (I : Ideal (Poly K 4)), IsProjectiveIdeal I → DimDegree I 1 2 → F ∈ I →
      finrank K (Submodule.span K (Projectivization.rep '' idealPoints I)) = 3 →
      CardBound (idealPoints I ∩ offSurfaceLines F) 6 ∨
        ∃ (V : Set (Vec (Alg K) 4)) (Ψ : Poly K 6), smoothConic (K := K) V ∧ chowConic V Ψ ∧
          (∀ x ∈ V, eval x (geometric F) = 0) ∧ idealPoints I ∩ offSurfaceLines F ⊆ descPoints V

/-- The points off the surface lines on low-degree components of one
auxiliary cut lie in a finite exceptional set or on a family of smooth
K-conics. The bound on the number of distinct conics uses the components
of this cut. -/
theorem surfaceCut_lowDegreeCover (geometry : cubicSurfaceConicGeometry)
    {K : Type} [Field K] [NumberField K] {F : Poly K 4} (hf : geoForm 3 F)
    {r : ℕ} (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ)
    (prime : ∀ i, IsProjectiveIdeal (I i)) (pos : ∀ i, 0 < δ i)
    (degree : ∀ i, DimDegree (I i) 1 (δ i)) (inside : ∀ i, F ∈ I i) :
    ∃ (Y : Set (Point K 4)) (V : Set (Set (Vec (Alg K) 4))), CardBound Y (6*r) ∧ CardBound V r ∧
      (∀ W ∈ V, smoothConic (K := K) W ∧ (∀ x ∈ W, eval x (geometric F) = 0) ∧
        ∃ Ψ : Poly K 6, chowConic W Ψ) ∧
      ∀ i, δ i < 3 → idealPoints (I i) ∩ offSurfaceLines F ⊆ Y ∪ {x | ∃ W ∈ V, x ∈ descPoints W} := by
  classical
  let points (i) := idealPoints (I i) ∩ offSurfaceLines F
  let short (i) := CardBound (points i) 6
  let conic (i) := ∃ (W : Set (Vec (Alg K) 4)) (Ψ : Poly K 6), smoothConic (K := K) W ∧ chowConic W Ψ ∧
    (∀ x ∈ W, eval x (geometric F) = 0) ∧ points i ⊆ descPoints W
  have alternatives (i) (low : δ i < 3) : short i ∨ conic i := by
    have hp := pos i
    rcases (show δ i = 1 ∨ δ i = 2 by omega) with one | two
    · exact Or.inl ((degreeOneCurve_offSurfaceLines F hf.1 _ (prime i) (one ▸ degree i) (inside i)).weaken (by norm_num))
    let U := Submodule.span K (Projectivization.rep '' idealPoints (I i))
    have deg : DimDegree (I i) 1 2 := two ▸ degree i
    have dim : finrank K U ≤ 3 := curve_rationalSpan_rank _ (prime i) deg
    by_cases lower : finrank K U ≤ 2
    · have limited := cubicSurface_smallSpan_offLines F hf.1 U lower
      exact Or.inl ((limited.subset (show points i ⊆ _ from fun q h ↦
        ⟨⟨h.1 F (inside i),h.2⟩,Submodule.subset_span ⟨q,h.1,rfl⟩⟩)).weaken (by norm_num))
    exact geometry K F hf _ (prime i) deg (inside i) (show finrank K U = 3 by omega)
  let eligible := {i : Fin r // δ i < 3 ∧ ¬short i}
  choose W Ψ smooth chow onF covers using fun i : eligible ↦ (alternatives i.val i.property.1).resolve_left i.property.2
  let part (i : Fin r) := if short i then points i else ∅
  have per (i) : CardBound (part i) 6 := by
    dsimp only [part]; split_ifs with h
    · exact h
    · exact ⟨Set.finite_empty, by norm_num⟩
  have tiny := cardBound_of_finite_cover _ part (fun _ h ↦ Set.mem_iUnion.mp h) per
  have size : (Set.range W).ncard ≤ r := by
    rw [show Set.range W = W '' Set.univ by simp]
    exact (Set.ncard_image_le Set.finite_univ).trans (by
      simpa [eligible,Nat.card_eq_fintype_card] using Fintype.card_subtype_le (fun i : Fin r ↦ δ i < 3 ∧ ¬short i))
  refine ⟨⋃ i, part i, Set.range W, by simpa only [Fintype.card_fin,mul_comm] using tiny,
    ⟨Set.finite_range _,Nat.cast_le.mpr size⟩, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩; exact ⟨smooth i,onF i,Ψ i,chow i⟩
  · intro i low x hx
    by_cases small : short i
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i,by simpa [part,small] using (show x ∈ points i from hx)⟩)
    · let j : eligible := ⟨i,low,small⟩
      exact Or.inr ⟨W j,Set.mem_range_self j,covers j hx⟩

/-- The local cubic surface count is uniform in the equation over a fixed number field. It uses
the auxiliary cover, the published curve bounds, the family and individual residual conic
estimates, and the geometric section hypotheses. -/
theorem goodCubicSurface_of_curves (aux : Claim.surfaceAndConicCovers) (curves : ProjectiveCurvePointBounds)
    (conics : Claim.residualConics) (lines : goodSurfaceLinesGeometry) (geometry : cubicSurfaceConicGeometry) :
    goodCubicSurfaceEstimate := by
  classical
  intro K _ _
  obtain ⟨H, hH, good⟩ := lines K
  obtain ⟨M, hM, cover⟩ := cubicSurface_curveCover aux K
  obtain ⟨a, ha, higher⟩ := surfaceCurveCover_highDegrees_of_curves curves K M hM
  obtain ⟨c, hc, conicPts⟩ := surfaceCurveCover_conicPoints conics K M hM
  let C := max H (6*M+c+a)
  refine ⟨C, lt_of_lt_of_le hH (le_max_left ..), ?_⟩
  intro F hf sing rank
  obtain ⟨nonruled, nlines⟩ := good F hf sing rank
  refine ⟨nlines.weaken (le_max_left ..), ?_⟩
  intro T hT
  have unit : 1 ≤ T := by linarith
  have pt := zero_lt_one.trans_le unit
  obtain ⟨Z, total⟩ := cover F hf T hT
  obtain ⟨Y,V,tiny,num,members,coverLow⟩ := surfaceCut_lowDegreeCover geometry hf Z.curve Z.degree
    Z.prime Z.positive Z.dimDegree Z.containsForm
  have size : (Z.size:ℝ) ≤ M*T^(7/8:ℝ) := Z.size_le_degreeSum.trans total
  have conicBound := conicPts F hf nonruled T hT V (num.weaken size) members
  have small : CardBound Y ((6*M)*T^(16/9:ℝ)) := tiny.weaken (calc
    _ ≤ 6*(M*T^(7/8:ℝ)) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by norm_num)) (by positivity))
  have both := (small.union conicBound).union (higher F T hT Z total)
  refine (both.subset ?_).weaken ?_
  · rintro q ⟨⟨onF,away⟩,height⟩
    obtain ⟨i,mem⟩ := Z.covers q ⟨onF,height⟩
    by_cases large : 3 ≤ Z.degree i
    · exact Or.inr ⟨⟨i,large,mem⟩,height⟩
    rcases coverLow i (lt_of_not_ge large) ⟨mem,away⟩ with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h,height⟩)
  · rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg pt.le _)

theorem goodCubicSurface_of_curveGeometry (aux : Claim.surfaceAndConicCovers) (pub : Claim.publishedCounting)
    (conics : Claim.residualConics) (lines : goodSurfaceLinesGeometry) (geometry : cubicSurfaceConicGeometry) :
    goodCubicSurfaceEstimate :=
  goodCubicSurface_of_curves aux (projectiveCurvePointBounds_of_published pub) conics lines geometry

end DimensionGrowth
