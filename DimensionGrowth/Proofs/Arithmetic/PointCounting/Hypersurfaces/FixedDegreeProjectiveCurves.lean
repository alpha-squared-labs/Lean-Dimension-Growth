/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.NongeometricCurvePoints
import Mathlib.Tactic

/-! Rational points on integral projective curves over a fixed number
field. The degree is fixed before choosing the constant. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Both logarithms in the plane determinant bound can be absorbed with
the exact height exponent. The negative power of the equation height
controls its logarithm uniformly even when the height is unbounded. -/
private theorem planeCover_powerCost (δ : ℕ) (degree : 2 ≤ δ) :
    ∃ D > (0:ℝ), ∀ T h : ℝ, 2 ≤ T → 1 ≤ h →
      projectiveCoverCost 1 δ T h ≤ D*T^(2/(δ:ℝ)) := by
  let a := 2/(δ:ℝ)
  let b := 1/((δ:ℝ)*δ)
  have pos : (0:ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  have pa : 0 < a := by dsimp [a]; positivity
  have pb : 0 < b := by dsimp [b]; positivity
  have logTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨(1+Real.log 2+1/a)+(1+Real.log 2+1/b),by positivity,?_⟩
  intro T h hT hh
  have Tpos : 0 < T := by linarith
  have hpos : 0 < h := by linarith
  have growth := Real.one_le_rpow (by linarith : 1 ≤ T) pa.le
  have decay := Real.rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.mpr pb.le)
  have logHeight : h^(-b)*Real.log h ≤ 1/b := by
    calc
      _ ≤ h^(-b)*(h^b/b) := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hpos.le pb)
        (Real.rpow_nonneg hpos.le _)
      _ = _ := by rw [←mul_div_assoc,←Real.rpow_add hpos,neg_add_cancel,Real.rpow_zero]
  have logFactor : h^(-b)*(1+Real.log (2*h)) ≤ 1+Real.log 2+1/b := by
    rw [Real.log_mul (by norm_num) hpos.ne']
    have hconst := mul_le_mul_of_nonneg_right decay (by linarith : 0 ≤ 1+Real.log 2)
    linarith only [hconst,logHeight]
  have logT : 1+Real.log (2*T) ≤ (1+Real.log 2+1/a)*T^a := by
    rw [Real.log_mul (by norm_num) Tpos.ne']
    have hconst := le_mul_of_one_le_right (by linarith : 0 ≤ 1+Real.log 2) growth
    have bound := Real.log_le_rpow_div Tpos.le pa
    calc _ = (1+Real.log 2)+Real.log T := by ring
         _ ≤ (1+Real.log 2)*T^a+T^a/a := add_le_add hconst bound
         _ = _ := by ring
  have combine := add_le_add logT (mul_le_mul_of_nonneg_left logFactor (Real.rpow_nonneg Tpos.le a))
  simp only [projectiveCoverCost,Nat.cast_one,div_one,Real.rpow_one,one_mul,one_add_one_eq_two,neg_div]
  change 1+Real.log (2*T)+T^a*h^(-b)*(1+Real.log (2*h)) ≤ _
  calc
    _ ≤ (1+Real.log 2+1/a)*T^a+T^a*(1+Real.log 2+1/b) := by simpa only [mul_assoc] using combine
    _ = _ := by change _ = _*T^a; ring

/-- Every geometrically integral plane curve of fixed degree δ≥2 has
O_{K,δ}(B^{2/δ}) rational points on the relative-height ball. -/
theorem fixedDegreePlaneCurve_count (K : Type) [Field K] [NumberField K] (δ : ℕ) (degree : 2 ≤ δ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 3), geoForm δ F → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (hypersurface F) B) (C*B^(2/(δ:ℝ))) := by
  obtain ⟨D,cover⟩ : projectiveCoverAt K 1 δ := publishedCover.1 K 1 δ le_rfl degree
  obtain ⟨L,hL,budget⟩ := planeCover_powerCost δ degree
  let A := max 1 D
  have pos : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  have dp : 0 < (δ:ℝ) := by exact_mod_cast (show 0 < δ by omega)
  refine ⟨(δ:ℝ)*A*L,by positivity,?_⟩
  intro F hf B hB
  obtain ⟨m,G,hm,hom,proper,on⟩ := cover F B hf hB
  let S := atHeight (hypersurface F) B
  have finite : S.Finite := atHeight_finite _ _
  have cnt := projectivePlaneIntersection_card hf.1 hf.irreducible hom proper finite.toFinset
    (fun x hx ↦ (finite.mem_toFinset.mp hx).1) (fun x hx ↦ on (finite.mem_toFinset.mp hx))
  rw [←Set.ncard_eq_toFinset_card S finite] at cnt
  have hh : 1 ≤ coeffHeight F := Height.one_le_mulHeight _
  have cost := (zero_le_one.trans (projectiveCoverCost_one_le 1 δ hB hh))
  have mBound := hm.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 D) cost).trans
    (mul_le_mul_of_nonneg_left (budget B _ hB hh) pos.le))
  refine ⟨finite,(show (S.ncard:ℝ) ≤ (δ:ℝ)*m by exact_mod_cast cnt).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left mBound dp.le).trans_eq (by dsimp only [A]; ring)

/-- For any fixed ambient dimension and degree δ≥2, every integral
projective curve has O_{K,N,δ}(B^{2/δ}) rational points. The count uses
the original number-field relative height and includes curves that split
geometrically; the degree-two case consequently has a linear bound. -/
theorem fixedDegreeProjectiveCurve_count (K : Type) [Field K] [NumberField K] (N δ : ℕ) (degree : 2 ≤ δ) :
    ∃ C > (0:ℝ), ∀ (I : Ideal (Poly K (N+1))), IsProjectiveIdeal I → DimDegree I 1 δ →
      ∀ B : ℝ, 2 ≤ B → CardBound (atHeight (idealPoints I) B) (C*B^(2/(δ:ℝ))) := by
  obtain ⟨_,field⟩ := finiteProjection N δ degree
  obtain ⟨c,_,project⟩ := field K
  obtain ⟨D,hD,plane⟩ := fixedDegreePlaneCurve_count K δ degree
  let a := 2/(δ:ℝ)
  let L := max 1 c
  have L1 : 1 ≤ L := le_max_left ..
  have Lpos : 0 < L := zero_lt_one.trans_le L1
  have dp : 0 < (δ:ℝ) := by exact_mod_cast (show 0 < δ by omega)
  have pa : 0 ≤ a := by dsimp only [a]; positivity
  let C := max ((δ:ℝ)^2) ((δ:ℝ)*D*L^a)
  refine ⟨C,lt_of_lt_of_le (sq_pos_of_pos dp) (le_max_left ..),?_⟩
  intro I prime dim B hB
  have finite := atHeight_finite (idealPoints I) B
  have Bpos : 0 ≤ B := by linarith
  have growth : 1 ≤ B^a := Real.one_le_rpow (by linarith) pa
  by_cases geom : primeGeometric I
  · obtain ⟨_,F,_,hf,_,bound⟩ := project I 1 prime geom dim
    have inc : atHeight (hypersurface F) (c*B) ⊆ atHeight (hypersurface F) (L*B) :=
      fun x hx ↦ ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) Bpos)⟩
    have card := (bound B hB).trans (Nat.mul_le_mul_left δ (Set.ncard_le_ncard inc (atHeight_finite ..)))
    have count := (plane F hf (L*B) (hB.trans (le_mul_of_one_le_left Bpos L1))).2
    refine ⟨finite,(show ((atHeight (idealPoints I) B).ncard:ℝ) ≤ (δ:ℝ)*((atHeight (hypersurface F) (L*B)).ncard:ℝ)
      by exact_mod_cast card).trans ((mul_le_mul_of_nonneg_left count dp.le).trans ?_)⟩
    change (δ:ℝ)*(D*(L*B)^a) ≤ C*B^a
    rw [Real.mul_rpow Lpos.le Bpos]
    calc _ = ((δ:ℝ)*D*L^a)*B^a := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg Bpos _)
  · obtain ⟨all,size⟩ := nongeometricCurve_projectiveCount I prime dim geom
    have card := (Set.ncard_le_ncard (show atHeight (idealPoints I) B ⊆ idealPoints I from fun _ h ↦ h.1) all).trans size
    refine ⟨finite,(show ((atHeight (idealPoints I) B).ncard:ℝ) ≤ (δ:ℝ)^2 by exact_mod_cast card).trans ?_⟩
    exact (le_mul_of_one_le_right (sq_nonneg _) growth).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg Bpos _))

/-- The dimension-one case of dimension growth has no epsilon loss,
uniformly in the original embedding and equation at each fixed degree. -/
theorem curveDimensionGrowth (K : Type) [Field K] [NumberField K] (N δ : ℕ) (degree : 2 ≤ δ) :
    varietyEstimate K N δ (· = 1) 0 := by
  obtain ⟨C,hC,curves⟩ := fixedDegreeProjectiveCurve_count K N δ degree
  refine ⟨C,hC,?_⟩
  rintro I _ prime dim rfl B hB
  have positive : (0:ℝ)<δ := by exact_mod_cast (show 0<δ by omega)
  have exponent : 2/(δ:ℝ) ≤ 1 := (div_le_one positive).mpr (by exact_mod_cast degree)
  exact (curves I prime dim B hB).weaken (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using exponent)) hC.le)

end DimensionGrowth
