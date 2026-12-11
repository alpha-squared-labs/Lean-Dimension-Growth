/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineHeightLayers
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import Mathlib.Tactic

/-! Rational points on a geometrically integral surface of fixed degree
at least four in projective three-space over a number field. The four
plane tests count the contained lines, including the generators of a
ruled surface. An auxiliary section selects the lines that must be paid
for in the original height ball. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- At degree four the height exponent of the determinant cover is at
most 3/4. The margin up to 7/8 absorbs its logarithmic factors and
allows the estimates for the nonlinear components to be reused. -/
theorem fixedDegreeSurface_curveCover (K : Type) [Field K] [NumberField K]
    (δ : ℕ) (degree : 4 ≤ δ) :
    ∃ M > (0:ℝ), ∀ (F : Poly K 4), geoForm δ F → ∀ B ≥ (2:ℝ),
      ∃ Z : SurfaceCurveCover F B, (∑ i, (Z.degree i : ℝ)) ≤ M*B^(7/8:ℝ) := by
  have dFour : (4:ℝ) ≤ δ := by exact_mod_cast degree
  have dp : (0:ℝ) < δ := by linarith
  let r := (δ:ℝ)^(1/2:ℝ)
  have root : (2:ℝ) ≤ r := by
    rw [show r=Real.sqrt (δ:ℝ) by rw [Real.sqrt_eq_rpow]]
    exact (Real.le_sqrt (by norm_num) dp.le).mpr (by linarith)
  have slope : ((2:ℝ)+1)/(2*r) ≤ 3/4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨D,dPos,aux⟩ := fixedDegreeCover publishedCover.1 K 2 δ (by decide) (by omega)
    (1/8) (by norm_num)
  refine ⟨δ*(2*D), by positivity, ?_⟩
  intro F geo B big
  have bOne : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bOne
  obtain ⟨m,G,size,hom,proper,cover⟩ := aux F B geo big
  have decay : coeffHeight F^(-1/((2:ℝ)*δ*r)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Height.one_le_mulHeight _)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith)))
  have term : B^(((2:ℝ)+1)/(2*r))*coeffHeight F^(-1/((2:ℝ)*δ*r)) ≤ B^(3/4:ℝ) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg bp.le _) decay).trans
      (Real.rpow_le_rpow_of_exponent_le bOne slope)
  have mBound : (m:ℝ) ≤ (2*D)*B^(7/8:ℝ) := by
    have factor : 1+B^(((2:ℝ)+1)/(2*r))*coeffHeight F^(-1/((2:ℝ)*δ*r)) ≤ 2*B^(3/4:ℝ) := by
      linarith only [term,Real.one_le_rpow bOne (by norm_num : (0:ℝ) ≤ 3/4)]
    apply size.trans
    apply (mul_le_mul_of_nonneg_left factor (by positivity : 0 ≤ D*B^(1/8:ℝ))).trans_eq
    rw [show (7/8:ℝ) = 1/8+3/4 by norm_num, Real.rpow_add bp]
    ring
  obtain ⟨n,I,d,budget,prime,positive,dim,contains,points⟩ :=
    surfaceSection_curveFamily geo (by omega) hom proper
  let Z : SurfaceCurveCover F B := ⟨n,I,d,prime,positive,dim,contains,
    fun p hp ↦ points p.rep p.rep_ne_zero hp.1 (cover hp)⟩
  refine ⟨Z,?_⟩
  calc
    (∑ i, (d i:ℝ)) ≤ (m:ℝ)*δ := by exact_mod_cast budget
    _ ≤ _ := (mul_le_mul_of_nonneg_right mBound dp.le).trans_eq (by ring)

/-- For any fixed number field and fixed degree at least four, all
geometrically integral surfaces in the original projective three-space
satisfy the same B²(1+log B) bound. -/
theorem fixedDegreeSurface_count (K : Type) [Field K] [NumberField K]
    (δ : ℕ) (degree : 4 ≤ δ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 4), geoForm δ F → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) B) (C*B^2*(1+Real.log B)) := by
  obtain ⟨M,mPos,cover⟩ := fixedDegreeSurface_curveCover K δ degree
  obtain ⟨A,aPos,higher⟩ := surfaceCurveCover_highDegrees_of_curves projectiveCurvePointBounds_proved K M mPos
  obtain ⟨D,dPos,conics⟩ := surfaceCurveCover_degreeTwoPoints_of_curves projectiveCurvePointBounds_proved K M mPos
  obtain ⟨L,lPos,lines⟩ := fixedDegreeSurface_selectedLinePoints K δ degree M mPos
  have dp : 0 < (δ:ℝ) := by exact_mod_cast (show 0<δ by omega)
  refine ⟨δ*M+L+D+A,by positivity,?_⟩
  intro F geo B big
  have bOne : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bOne
  have logOne : 1 ≤ 1+Real.log B := le_add_of_nonneg_right (Real.log_nonneg bOne)
  obtain ⟨Z,total⟩ := cover F geo B big
  have size : (Z.size:ℝ) ≤ M*B := (Z.size_le_degreeSum.trans total).trans
    (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le bOne (by norm_num : (7/8:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one B)) mPos.le)
  let U (i : Fin Z.size) := Submodule.span K (Projectivization.rep '' idealPoints (Z.curve i))
  let active := Finset.univ.filter fun i ↦ Z.degree i=1 ∧ U i∈surfaceLines F
  let T := active.image U
  have incl : ↑T ⊆ surfaceLines F := by
    rintro W hW
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp hW
    exact (Finset.mem_filter.mp mem).2.2
  have tSize : T.card ≤ Z.size := (Finset.card_image_le.trans (Finset.card_le_univ active)).trans_eq (Fintype.card_fin _)
  have linePts := lines F geo B big T incl ((Nat.cast_le.mpr tSize).trans size)
  let V (i : Fin Z.size) := if Z.degree i=1 ∧ U i∉surfaceLines F then idealPoints (Z.curve i) else ∅
  have few (i) : CardBound (V i) (δ:ℝ) := by
    dsimp only [V]
    split_ifs with h
    · have rank := curve_rationalSpan_rank _ (Z.prime i) (show DimDegree (Z.curve i) 1 1 from h.1 ▸ Z.dimDegree i)
      exact (surfaceLine_properIntersection F geo.1 (by omega) _ rank h.2).subset
        (fun p hp ↦ ⟨hp _ (Z.containsForm i),Submodule.subset_span ⟨p,hp,rfl⟩⟩)
    · exact ⟨Set.finite_empty,by simp⟩
  have tiny := cardBound_of_finite_cover (⋃ i,V i) V (fun _ h ↦ Set.mem_iUnion.mp h) few
  have pad (a : ℝ) (ha : 0≤a) : a*B^2 ≤ a*B^2*(1+Real.log B) :=
    le_mul_of_one_le_right (mul_nonneg ha (sq_nonneg _)) logOne
  have tinyBudget : (Fintype.card (Fin Z.size):ℝ)*δ ≤ (δ*M)*B^2*(1+Real.log B) := by
    rw [Fintype.card_fin]
    apply (mul_le_mul_of_nonneg_right size dp.le).trans
    apply le_trans _ (pad _ (mul_nonneg dp.le mPos.le))
    calc
      M*B*δ = (δ*M)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg (sub_nonneg.mpr bOne) bp.le] : B≤B^2)
        (mul_nonneg dp.le mPos.le)
  have large := (higher F B big Z total).weaken (show A*B^(16/9:ℝ) ≤ A*B^2*(1+Real.log B) by
    apply le_trans _ (pad _ aPos.le)
    rw [←Real.rpow_two B]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bOne (by norm_num)) aPos.le)
  have allPts := (((tiny.weaken tinyBudget).union linePts).union ((conics F B big Z total).weaken (pad D dPos.le))).union large
  refine (allPts.subset ?_).weaken (le_of_eq (by ring))
  intro p hp
  obtain ⟨i,mem⟩ := Z.covers p hp
  by_cases largeDeg : 3 ≤ Z.degree i
  · exact Or.inr ⟨⟨i,largeDeg,mem⟩,hp.2⟩
  by_cases conic : Z.degree i=2
  · exact Or.inl (Or.inr ⟨⟨i,conic,mem⟩,hp.2⟩)
  have one : Z.degree i=1 := by have := Z.positive i; omega
  by_cases line : U i∈surfaceLines F
  · have chosen : U i∈T := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,one,line⟩)
    exact Or.inl (Or.inl (Or.inr ⟨⟨U i,chosen,Submodule.subset_span ⟨p,mem,rfl⟩⟩,hp.2⟩))
  · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,by simpa [V,one,line] using mem⟩)))

/-- The epsilon form used for the parameter surfaces of the cubic threefold count. -/
theorem fixedDegreeSurface_count_epsilon (K : Type) [Field K] [NumberField K] (δ : ℕ)
    (degree : 4 ≤ δ) (ε : ℝ) (positive : 0<ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 4), geoForm δ F → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) B) (C*B^(2+ε)) := by
  obtain ⟨M,mp,count⟩ := fixedDegreeSurface_count K δ degree
  refine ⟨M*(1+1/ε),by positivity,?_⟩
  intro F geo B big
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  have logBound : 1+Real.log B ≤ (1+1/ε)*B^ε := by
    have grow := Real.one_le_rpow bOne positive.le
    have log := Real.log_le_rpow_div bp.le positive
    calc _ ≤ B^ε+B^ε/ε := add_le_add grow log
         _ = _ := by ring
  apply (count F geo B big).weaken
  apply (mul_le_mul_of_nonneg_left logBound (mul_nonneg mp.le (sq_nonneg _))).trans_eq
  rw [Real.rpow_add bp,Real.rpow_two]
  ring

/-- All integral projective surfaces of a fixed degree at least two,
over the given field, including surfaces that split geometrically. The
constant is independent of the ideal in the chosen projective space. -/
theorem fixedDegreeIntegralSurface_count (K : Type) [Field K] [NumberField K] (N δ : ℕ)
    (degree : 2 ≤ δ) (ε : ℝ) (positive : 0<ε) : varietyEstimate K N δ (· = 2) ε := by
  by_cases three : δ=3
  · exact three ▸ (cubicSurfaces_proved K N).raiseExponent positive.le
  obtain ⟨C,pos,estimate⟩ := projectiveBound_of_projection finiteProjection conjugateIntersection
    K N 2 δ degree ε positive (by
      by_cases two : δ=2
      · subst δ
        simpa only [Nat.cast_ofNat,show (4:ℝ)-2=2 by norm_num] using quadrics K 4 ε positive
      simpa only [Nat.cast_ofNat] using fixedDegreeSurface_count_epsilon K δ (by omega) ε positive)
  exact ⟨C,pos,fun I d prime dim eq ↦ eq ▸ estimate I prime (eq ▸ dim)⟩

end DimensionGrowth
