/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarIntegralCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimensionInduction
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagIntegralModel
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels

/-! The projective estimate of the polar pencil estimates in singular codimension four with a
balanced integral equation in the original coordinates of each fixed number field. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The low-coefficient, short-free branch in ten or more coordinates.
The integral model is a scalar multiple of the very same equation. -/
theorem fourPolar_projectiveCount (rows : Claim.fourPolarRows) (diff : Claim.finiteTwoPrimeDifference)
    (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ singularCodim F 4 ∧ 8 ≤ effective F ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨m,mo,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨A,ao,normalize⟩ := cubicFrame_balanceCoefficients K
  refine ⟨A*m,one_le_mul_of_one_le_of_one_le ao mo,?_⟩
  intro η hp
  obtain ⟨k,kp,B₀,count⟩ := fourPolar_integralCount rows diff K n (n-6) hn (by omega) A η ao hp
  let e := (n:ℝ)-2+η
  let S := atHeight (Set.univ : Set (Point K n)) B₀
  let T := max (k*m^e) (S.ncard:ℝ)
  have pm := zero_lt_one.trans_le mo
  refine ⟨T,(mul_pos kp (Real.rpow_pos_of_pos pm _)).trans_le (le_max_left ..),?_⟩
  rintro F geo B big ⟨cod,rank,low,free⟩
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have inc : B≤m*B := le_mul_of_one_le_left bp.le mo
  by_cases large : B₀ ≤ m*B
  · obtain ⟨u,width⟩ := normalize n F
    let G := (u:K) • F
    have gp : geoForm 3 G := geoForm_scale geo u.ne_zero
    have active : effective G=effective F :=
      congrArg (fun V : Submodule K (Poly K n) ↦ finrank K V) (scaled_partialSpan F id u u.ne_zero)
    have sv : vertex G=vertex F := by
      ext x
      change polar ((u:K) • F) x=0 ↔ polar F x=0
      rw [polar_scale]
      simp [u.ne_zero]
    have sg : singularCone (geometric G)=singularCone (geometric F) := by
      ext x
      simp [G,singularCone,geometric,smul_eq_C_mul,u.ne_zero]
    have gc : singularCodim G 4 := by simpa only [singularCodim,sg] using cod
    obtain ⟨Q,model,_,_⟩ := integralFormModel G gp.1
      (one_le_mul_of_one_le_of_one_le ao (Height.one_le_mulHeight _)) width
    have cap := low.trans (Real.rpow_le_rpow bp.le inc (by norm_num : (0:ℝ)≤19/25))
    have size : largeCoefficients G (A*(m*B)^(19/25:ℝ)) := fun q hq ↦ ⟨(width q hq).1,
      fun v ↦ ((width q hq).2 v).trans (mul_le_mul_of_nonneg_left cap (zero_le_one.trans ao))⟩
    have no : shortFree G (A*(m*B)) := by simpa only [shortFree,sv,←mul_assoc] using free
    have bound := count (m*B) large Q (model ▸ gp) (model ▸ gc) (model ▸ (by omega : n-effective G<n-6))
      (model ▸ no) (model ▸ size)
    have same : zeroBox (map (algebraMap (𝓞 K) K) Q) (m*B)=zeroBox F (m*B) := by
      rw [model]; ext z; simp [zeroBox,G,smul_eq_C_mul,u.ne_zero]
    rw [same] at bound
    have rational := transfer F geo.1 B bo
    rw [show linearPullback idCoord.toLinearMap F=F from
      MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)] at rational
    refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr rational).trans (bound.2.trans ?_)⟩
    change k*(m*B)^e ≤ T*B^e
    rw [Real.mul_rpow pm.le bp.le,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _)
  · have sub : atHeight (hypersurface F) B ⊆ S := fun x hx ↦
      ⟨Set.mem_univ x,hx.2.trans (inc.trans (le_of_not_ge large))⟩
    have ep : 0≤e := by dsimp only [e]; linarith [show (10:ℝ)≤n by exact_mod_cast hn]
    exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr (Set.ncard_le_ncard sub (atHeight_finite _ _))).trans
      ((le_max_right ..).trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans (le_max_right ..))
        (Real.one_le_rpow bo ep)))⟩

/-- Direct inference `Claim.codimensionFour`. Once the five actual row witnesses are supplied,
the same-prime estimate follows by two finite translation bounds and
the short-vertex induction at fixed singular codimension. -/
theorem codimensionFour_of_polarRows (rows : Claim.fourPolarRows) (low : Claim.lowDimensionalCubics)
    (small : Claim.basesThroughFive) (strong : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (diff : Claim.twoPrimeDifference) : Claim.codimensionFour := by
  intro K _ _ n
  apply singularCodimension_of_shortFree low small ind K 4 n
  intro m hm
  obtain ⟨M,mo,points⟩ := fourPolar_projectiveCount rows diff.1 K m hm
  refine ⟨M,mo,((strong K m).union ((small K m).union points)).monoFamily ?_⟩
  rintro F B _ ⟨cod,free⟩
  by_cases large : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,large⟩
  by_cases tiny : effective F ≤ 7
  · exact Or.inr (Or.inl tiny)
  exact Or.inr (Or.inr ⟨cod,by omega,le_of_not_ge large,free⟩)

end DimensionGrowth
