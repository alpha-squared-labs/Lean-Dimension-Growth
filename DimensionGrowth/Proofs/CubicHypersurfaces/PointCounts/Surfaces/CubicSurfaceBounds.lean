/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineReciprocals
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceCurveCover
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem
import Mathlib.Data.Set.Card.Arithmetic

/-! The sharp surface estimate of the cubic surface count from the reciprocal heights of its
contained rational lines. Every nonlinear auxiliary component is counted
over its actual field of definition using the K-integral curve bound. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The published curve bound counts all degree-two K-prime components
in the cover, whether or not they are geometrically integral. -/
theorem surfaceCurveCover_degreeTwo_exponent_of_curves (curveBounds : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    (M α η : ℝ) (hM : 0 < M) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K 4, ∀ B : ℝ, 2 ≤ B →
      ∀ Z : SurfaceCurveCover F B, (∑ i, (Z.degree i : ℝ)) ≤ M*B^α →
      CardBound (atHeight {q | ∃ i, Z.degree i = 2 ∧ q ∈ idealPoints (Z.curve i)} B) (C*B^(α+(1+η))) := by
  classical
  obtain ⟨a,ha,curve⟩ := curveBounds K 3 (by decide)
  obtain ⟨D,hD,logs⟩ := logPower_height_bound 12 hη
  refine ⟨M*(4*a*D),by positivity,?_⟩
  intro F B hB Z total
  have pb : 0 < B := by linarith
  let S := atHeight {q : Point K 4 | ∃ i, Z.degree i = 2 ∧ q ∈ idealPoints (Z.curve i)} B
  let V (i : Fin Z.size) := if Z.degree i = 2 then atHeight (idealPoints (Z.curve i)) B else ∅
  have each (i) : CardBound (V i) ((4*a*D)*B^(1+η)) := by
    by_cases two : Z.degree i = 2
    · simp only [V,two,ite_true]
      have bound := (curve (Z.curve i) 2 B (Z.prime i) (two ▸ Z.dimDegree i) hB) (by decide)
      refine bound.weaken ?_
      norm_num at ⊢
      calc
        _ ≤ a*4*B*(D*B^η) := mul_le_mul_of_nonneg_left (logs B hB) (by positivity)
        _ = (4*a*D)*B^(1+η) := by rw [Real.rpow_add pb,Real.rpow_one]; ring
        _ ≤ _ := by norm_num
    · simp only [V,two,ite_false]
      exact ⟨Set.finite_empty,by simp; positivity⟩
  have cover (q) (hq : q ∈ S) : ∃ i, q ∈ V i := by
    obtain ⟨⟨i,h2,hq⟩,ht⟩ := hq
    exact ⟨i,by simp only [V,h2,ite_true]; exact ⟨hq,ht⟩⟩
  refine (cardBound_of_finite_cover S V cover each).weaken ?_
  rw [Fintype.card_fin]
  calc
    _ ≤ (M*B^α)*((4*a*D)*B^(1+η)) := mul_le_mul_of_nonneg_right (Z.size_le_degreeSum.trans total) (by positivity)
    _ = _ := by rw [Real.rpow_add pb α]; ring

theorem surfaceCurveCover_degreeTwo_exponent (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (M α η : ℝ) (hM : 0 < M) (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K 4, ∀ B : ℝ, 2 ≤ B →
      ∀ Z : SurfaceCurveCover F B, (∑ i, (Z.degree i : ℝ)) ≤ M*B^α →
      CardBound (atHeight {q | ∃ i, Z.degree i = 2 ∧ q ∈ idealPoints (Z.curve i)} B) (C*B^(α+(1+η))) :=
  surfaceCurveCover_degreeTwo_exponent_of_curves (projectiveCurvePointBounds_of_published pub) K M α η hM hη

theorem surfaceCurveCover_degreeTwoPoints_of_curves (curveBounds : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K]
    (M : ℝ) (hM : 0 < M) : ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K 4, ∀ B : ℝ, 2 ≤ B →
      ∀ Z : SurfaceCurveCover F B, (∑ i, (Z.degree i : ℝ)) ≤ M*B^(7/8:ℝ) →
      CardBound (atHeight {q | ∃ i, Z.degree i = 2 ∧ q ∈ idealPoints (Z.curve i)} B) (C*B^2) := by
  simpa only [show (7/8:ℝ)+(1+1/8) = 2 by norm_num, Real.rpow_two] using
    surfaceCurveCover_degreeTwo_exponent_of_curves curveBounds K M (7/8) (1/8) hM (by norm_num)

theorem surfaceCurveCover_degreeTwoPoints (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (M : ℝ) (hM : 0 < M) : ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K 4, ∀ B : ℝ, 2 ≤ B →
      ∀ Z : SurfaceCurveCover F B, (∑ i, (Z.degree i : ℝ)) ≤ M*B^(7/8:ℝ) →
      CardBound (atHeight {q | ∃ i, Z.degree i = 2 ∧ q ∈ idealPoints (Z.curve i)} B) (C*B^2) :=
  surfaceCurveCover_degreeTwoPoints_of_curves (projectiveCurvePointBounds_of_published pub) K M hM

/-- For each surface this proof only needs the sum of reciprocal heights
over finite subsets of its Fano locus. The implied constant is chosen
before the surface, its auxiliary cover and the height. -/
theorem cubicSurface_of_reciprocals_and_curves (lineCount : Claim.lineCount) (curveBounds : ProjectiveCurvePointBounds)
    (aux : Claim.surfaceAndConicCovers) (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K 4, geoForm 3 F →
      (∀ T : Finset (Submodule K (Vec K 4)), ↑T ⊆ surfaceLines F → ∑ U ∈ T, (planeHeight U)⁻¹ ≤ A) →
      ∀ B : ℝ, 2 ≤ B → CardBound (atHeight (hypersurface F) B) (C*B^2) := by
  classical
  obtain ⟨M,hM,cover⟩ := cubicSurface_curveCover aux K
  obtain ⟨a,ha,higher⟩ := surfaceCurveCover_highDegrees_of_curves curveBounds K M hM
  obtain ⟨c,hc,conics⟩ := surfaceCurveCover_degreeTwoPoints_of_curves curveBounds K M hM
  obtain ⟨l,hl,lines⟩ := lineCount K 4
  refine ⟨3*M + l*(M+A)+c+a,by positivity,?_⟩
  intro F hf recips B hB
  have unit : 1 ≤ B := by linarith
  obtain ⟨Z,total⟩ := cover F hf B hB
  let U (i : Fin Z.size) := Submodule.span K (Projectivization.rep '' idealPoints (Z.curve i))
  let active := Finset.univ.filter fun i ↦ Z.degree i = 1 ∧ U i ∈ surfaceLines F
  let T := active.image U
  have incl : ↑T ⊆ surfaceLines F := by
    intro W hW
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hW
    exact (Finset.mem_filter.mp mem).2.2
  have size : (Z.size:ℝ) ≤ M*B^2 := (Z.size_le_degreeSum.trans total).trans
    (mul_le_mul_of_nonneg_left (by rw [← Real.rpow_two B]; exact Real.rpow_le_rpow_of_exponent_le unit (by norm_num)) hM.le)
  have short := finiteSurfaceLines_pointCount F T incl B l A hl.le (recips T incl)
    (fun W hW ↦ lines W hW.1 B hB)
  have paid := short.weaken (show l*((T.card:ℝ)+B^2*A) ≤ (l*(M+A))*B^2 by
    have t : T.card ≤ Z.size := (Finset.card_image_le.trans (Finset.card_le_univ active)).trans_eq (Fintype.card_fin _)
    calc
      _ ≤ l*(M*B^2+B^2*A) := mul_le_mul_of_nonneg_left (add_le_add ((Nat.cast_le.mpr t).trans size) le_rfl) hl.le
      _ = _ := by ring)
  let V (i : Fin Z.size) := if Z.degree i = 1 ∧ U i ∉ surfaceLines F then idealPoints (Z.curve i) else ∅
  have small (i) : CardBound (V i) 3 := by
    dsimp only [V]
    split_ifs with h
    · have rank := curve_rationalSpan_rank _ (Z.prime i) (show DimDegree (Z.curve i) 1 1 from h.1 ▸ Z.dimDegree i)
      exact (cubicSurface_smallSpan_proper F hf.1 _ rank h.2).subset
        (fun q hq ↦ ⟨hq _ (Z.containsForm i),Submodule.subset_span ⟨q,hq,rfl⟩⟩)
    · exact ⟨Set.finite_empty,by norm_num⟩
  have tiny := (cardBound_of_finite_cover (⋃ i,V i) V (fun q h ↦ Set.mem_iUnion.mp h) small).weaken
    (show (Fintype.card (Fin Z.size):ℝ)*3 ≤ (3*M)*B^2 by rw [Fintype.card_fin]; linarith [size])
  have large := (higher F B hB Z total).weaken (show a*B^(16/9:ℝ) ≤ a*B^2 by
    rw [← Real.rpow_two B]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by norm_num)) ha.le)
  have all := ((tiny.union paid).union (conics F B hB Z total)).union large
  refine (all.subset ?_).weaken (by ring_nf; rfl)
  intro q hq
  obtain ⟨i,mem⟩ := Z.covers q hq
  by_cases big : 3 ≤ Z.degree i
  · exact Or.inr ⟨⟨i,big,mem⟩,hq.2⟩
  by_cases two : Z.degree i = 2
  · exact Or.inl (Or.inr ⟨⟨i,two,mem⟩,hq.2⟩)
  have one : Z.degree i = 1 := by have := Z.positive i; omega
  by_cases line : U i ∈ surfaceLines F
  · have chosen : U i ∈ T := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,one,line⟩)
    exact Or.inl (Or.inl (Or.inr ⟨⟨U i,chosen,Submodule.subset_span ⟨q,mem,rfl⟩⟩,hq.2⟩))
  · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,by simpa [V,one,line] using mem⟩)))

theorem cubicSurface_of_reciprocal_heights (lineCount : Claim.lineCount) (pub : Claim.publishedCounting)
    (aux : Claim.surfaceAndConicCovers) (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K 4, geoForm 3 F →
      (∀ T : Finset (Submodule K (Vec K 4)), ↑T ⊆ surfaceLines F → ∑ U ∈ T, (planeHeight U)⁻¹ ≤ A) →
      ∀ B : ℝ, 2 ≤ B → CardBound (atHeight (hypersurface F) B) (C*B^2) :=
  cubicSurface_of_reciprocals_and_curves lineCount (projectiveCurvePointBounds_of_published pub) aux K A hA

/-- The cubic surface bound from a sublinear Fano height count on the ruled surfaces. Non-ruled
surfaces have uniformly boundedly many geometric lines. -/
theorem cubicSurfaces_of_curves_and_lineParameters (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (lines : Claim.lineCount) (curveBounds : ProjectiveCurvePointBounds) (aux : Claim.surfaceAndConicCovers)
    (parameters : ruledSurfaceLineParameterEstimate) :
    Claim.cubicSurfaces := by
  obtain ⟨a,pa,nr⟩ := nonruledRationalSurfaceLines_count
  intro K _ _ N
  obtain ⟨h,ph,par⟩ := parameters K
  let M := max a h
  have pos : 0 < M := pa.trans_le (le_max_left ..)
  obtain ⟨A,ha,sum⟩ := surfaceLines_reciprocal_sum (K := K) M pos
  obtain ⟨C,hC,count⟩ := cubicSurface_of_reciprocals_and_curves lines curveBounds aux K A ha.le
  have hyper : ∃ c : ℝ, 0 < c ∧ ∀ F : Poly K (2+2), geoForm 3 F → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (hypersurface F) B) (c*B^((2:ℝ)+0)) := by
    refine ⟨C,hC,?_⟩
    intro F hf B hB
    simpa using count F hf (sum F (by
      intro R hR
      have one : 1 ≤ R^(3/4:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      by_cases ruledF : ruled (geometric F)
      · exact (par F hf ruledF R hR).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith))
      · exact ((nr K F hf ruledF).subset
          (show {U ∈ surfaceLines F | planeHeight U ≤ R} ⊆ surfaceLines F from fun _ h ↦ h.1)).weaken
          ((le_max_left ..).trans (le_mul_of_one_le_right pos.le one)))) B hB
  obtain ⟨c,pc,est⟩ := projectiveBound_of_projection_nonneg proj desc K N 2 3 (by decide) 0 (by norm_num) hyper
  exact ⟨c,pc,fun I d prime deg eq ↦ eq ▸ est I prime (eq ▸ deg)⟩

theorem cubicSurfaces_of_ruledLineParameters (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (lines : Claim.lineCount) (pub : Claim.publishedCounting) (aux : Claim.surfaceAndConicCovers)
    (parameters : ruledSurfaceLineParameterEstimate) :
    Claim.cubicSurfaces :=
  cubicSurfaces_of_curves_and_lineParameters desc proj lines (projectiveCurvePointBounds_of_published pub) aux parameters

end DimensionGrowth
