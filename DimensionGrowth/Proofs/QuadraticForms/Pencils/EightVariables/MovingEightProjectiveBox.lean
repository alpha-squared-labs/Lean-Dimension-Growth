/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTenCoordinates
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagIntegralModel
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels

/-! The last projective transfer for the moving eight-variable model uses
a balanced scalar multiple of the same cubic in the original coordinates.
The cube root of that scalar occurs only in the geometric presentation. -/

@[expose] public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingEightPair

theorem movingEight_scale {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {F : Poly k n}
    {a : k} (nz : a≠0) (hom : F.IsHomogeneous 3) (moving : movingEight F) : movingEight (a • F) := by
  obtain ⟨P,b,H,hb,hH,base,reg,members,L,onto,values⟩ := moving
  obtain ⟨s,root⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0<3)
  have ns : s≠0 := fun z ↦ nz (by simpa [z] using root.symm)
  refine ⟨P,b,H,hb,hH,base,reg,members,s • L,?_,?_⟩
  · exact LinearMap.range_eq_top.mp ((LinearMap.range_smul L s ns).trans (LinearMap.range_eq_top.mpr onto))
  intro x
  rw [smul_eq_C_mul,map_mul,eval_C,←root,←hom.eval_smul,values,map_smul,LinearMap.smul_apply]

/-- Uniform large-box counting for the moving eight-variable family in ten
integral coordinates. The short-vertex dilation may depend on the chosen
coefficient dilation and is fixed before ε and the equation. -/
def tenIntegralBound (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ A ≥ (1:ℝ), ∃ R ≥ (1:ℝ), ∀ ε > (0:ℝ), ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, 2≤B →
    ∀ F : Poly (𝓞 K) 10, let G := map (algebraMap (𝓞 K) K) F
    geoForm 3 G → effective G=8 → movingEight (geometric G) →
    largeCoefficients G (A*B^(19/25:ℝ)) → shortFree G (R*B) → CardBound (zeroBox G B) (C*B^(8+ε))

/-- Large integral boxes suffice for the entire low-coefficient projective
range, with a constant uniform in the cubic at every height B≥2. -/
theorem ten_projective_of_integral (K : Type) [Field K] [NumberField K] (boxes : tenIntegralBound K) :
    ∃ M ≥ (1:ℝ), withEpsilon K 10 (fun F B ↦ effective F=8 ∧ movingEight (geometric F) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  let idCoord := LinearEquiv.refl K (Vec K 10)
  obtain ⟨m,mo,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨A,ao,normalize⟩ := cubicFrame_balanceCoefficients K
  obtain ⟨R,ro,est⟩ := boxes A ao
  refine ⟨R*m,one_le_mul_of_one_le_of_one_le ro mo,?_⟩
  intro ε ep
  obtain ⟨c,cp,B₀,count⟩ := est ε ep
  let e := 8+ε
  let small := atHeight (Set.univ : Set (Point K 10)) B₀
  let C := max (c*m^e) (small.ncard:ℝ)
  have mp := zero_lt_one.trans_le mo
  refine ⟨C,(mul_pos cp (Real.rpow_pos_of_pos mp _)).trans_le (le_max_left ..),?_⟩
  rintro F geo B two ⟨eff,moving,low,free⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have inc : B≤m*B := le_mul_of_one_le_left bp.le mo
  rw [show ((10:ℕ):ℝ)-2=(8:ℝ) by norm_num]
  by_cases high : B₀≤m*B
  · obtain ⟨u,width⟩ := normalize 10 F
    let G := (u:K) • F
    have gp : geoForm 3 G := geoForm_scale geo u.ne_zero
    have active : effective G=effective F :=
      congrArg (fun V : Submodule K (Poly K 10) ↦ finrank K V) (scaled_partialSpan F id u u.ne_zero)
    have scale : geometric G=algebraMap K (Alg K) (u:K) • geometric F := by
      simp only [G,geometric,smul_eq_C_mul,map_mul,map_C]
    have model : movingEight (geometric G) := scale ▸ movingEight_scale
      ((map_ne_zero (algebraMap K (Alg K))).mpr u.ne_zero) (geo.1.map _) moving
    have sv : vertex G=vertex F := by
      ext x
      change polar ((u:K) • F) x=0 ↔ polar F x=0
      rw [polar_scale]
      simp [u.ne_zero]
    obtain ⟨Q,eq,_,_⟩ := integralFormModel G gp.1 (one_le_mul_of_one_le_of_one_le ao (Height.one_le_mulHeight _)) width
    have cap := low.trans (Real.rpow_le_rpow bp.le inc (by norm_num : (0:ℝ)≤19/25))
    have size : largeCoefficients G (A*(m*B)^(19/25:ℝ)) := fun d hd ↦ ⟨(width d hd).1,
      fun v ↦ ((width d hd).2 v).trans (mul_le_mul_of_nonneg_left cap (zero_le_one.trans ao))⟩
    have no : shortFree G (R*(m*B)) := by simpa only [shortFree,sv,←mul_assoc] using free
    have bound := count (m*B) high (two.trans inc) Q (eq ▸ gp) (eq ▸ active.trans eff)
      (eq ▸ model) (eq ▸ size) (eq ▸ no)
    have same : zeroBox (map (algebraMap (𝓞 K) K) Q) (m*B)=zeroBox F (m*B) := by
      rw [eq]; ext z; simp [G,zeroBox,smul_eq_C_mul,u.ne_zero]
    rw [same] at bound
    have projective := transfer F geo.1 B one
    rw [show linearPullback idCoord.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at projective
    refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr projective).trans (bound.2.trans ?_)⟩
    change c*(m*B)^e≤C*B^e
    rw [Real.mul_rpow mp.le bp.le,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _)
  · have sub : atHeight (hypersurface F) B⊆small := fun x hx ↦ ⟨Set.mem_univ x,hx.2.trans (inc.trans (le_of_not_ge high))⟩
    refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (Set.ncard_le_ncard sub (atHeight_finite _ _))).trans ?_⟩
    exact (le_max_right ..).trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans (le_max_right ..))
      (Real.one_le_rpow one (by linarith)))

theorem movingEight_of_tenIntegral (six : Claim.cubicSixfolds) (seven : Claim.cubicSevenfolds)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction)
    (boxes : ∀ (K : Type) [Field K] [NumberField K], tenIntegralBound K) : Claim.movingEightModel := by
  apply movingEight_of_tenIntermediate six seven strong ind
  intro K _ _
  obtain ⟨M,mo,projective⟩ := ten_projective_of_integral K (boxes K)
  exact ⟨M,mo,projective.monoFamily fun _ _ _ ⟨eff,model,_,low,free⟩ ↦ ⟨eff,model,low.le,free⟩⟩

end DimensionGrowth.MovingEightPair
