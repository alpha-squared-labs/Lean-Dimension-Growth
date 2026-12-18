/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarShortFreeZeroBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSixCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimensionInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagIntegralModel
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels


/-! The six-dimensional smooth block and the original displacement average both
keep their exponents. Retain the sharp bound in PolarFiveProjectiveCount. -/
@[expose] public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

def Claim.sharpPolarFive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
    ∃ R ≥ (1:ℝ), sharp K n (fun F B ↦ (∃ c≥5,singularCodim F c) ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (R*B))

theorem SharpFamily.freeLarge (good : Claim.goodReduction) (gauss : Claim.quadraticAndScalarSums)
    (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget) :
    Claim.sharpPolarFive := by
  intro K _ _ n large
  obtain ⟨s,rfl⟩ : ∃ s,n=6+(s+1) := ⟨n-7,by omega⟩
  let n := 6+(s+1)
  obtain ⟨m,mo,frame⟩ := sixPolar_boxCoordinates K s
  obtain ⟨a,ao,normalize⟩ := cubicFrame_balanceCoefficients K
  let A := a*m
  have wide : 1≤A := one_le_mul_of_one_le_of_one_le ao mo
  obtain ⟨k,kp,B₀,count⟩ := polarShortFree_zeroBox good gauss slice weil budget K s large A wide
  let R := m*(A*m)
  have mp := zero_lt_one.trans_le mo
  refine ⟨R,one_le_mul_of_one_le_of_one_le mo (one_le_mul_of_one_le_of_one_le wide mo),?_⟩
  let η := (0:ℝ)
  have hp : 0 ≤ η := le_rfl
  let p := (n:ℝ)-2
  let S := atHeight (Set.univ : Set (Point K n)) B₀
  let C := max (k*m^p) (S.ncard:ℝ)
  refine ⟨C,(mul_pos kp (Real.rpow_pos_of_pos mp _)).trans_le (le_max_left ..),?_⟩
  rintro F geo B two ⟨cod,low,free⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have width : B≤ m*B := le_mul_of_one_le_left bp.le mo
  by_cases active : B₀≤ m*B
  · obtain ⟨G,geom,height,smooth,avoid,transfer⟩ := frame F geo cod
    obtain ⟨u,balanced⟩ := normalize n G
    let P := (u:K) • G
    have hpG : geoForm 3 P := geoForm_scale geom u.ne_zero
    obtain ⟨Q,model,hom,_⟩ := integralFormModel P hpG.1
      (one_le_mul_of_one_le_of_one_le ao (Height.one_le_mulHeight _)) balanced
    have coeffCap : a*coeffHeight G≤A*(m*B)^(19/25:ℝ) := calc
      _ ≤ a*(m*coeffHeight F) := mul_le_mul_of_nonneg_left height (zero_le_one.trans ao)
      _ ≤ A*(m*B)^(19/25:ℝ) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (low.trans (Real.rpow_le_rpow bp.le width (by norm_num))) (zero_le_one.trans wide)
    have size : largeCoefficients P (A*(m*B)^(19/25:ℝ)) := fun v hv ↦ ⟨(balanced v hv).1,
      fun place ↦ ((balanced v hv).2 place).trans coeffCap⟩
    have radius : shortFree G (A*(m*B)) := avoid _ (one_le_mul_of_one_le_of_one_le wide (one.trans width))
      (by simpa only [R,mul_assoc] using free)
    have sameVertex : vertex P=vertex G := by
      ext x
      change polar ((u:K) • G) x=0 ↔ polar G x=0
      rw [polar_scale]
      simp [u.ne_zero]
    have clean : singularCone (geometric (freezeTrailing (0:Vec K (s+1)) P))⊆{0} := by
      simpa [P,smul_eq_C_mul,geometric,singularCone,freezeTrailing,u.ne_zero] using smooth
    have no : shortFree P (A*(m*B)) := by simpa only [shortFree,sameVertex] using radius
    have result := count (m*B) active Q hom (model ▸ size) (model ▸ no) (model ▸ clean)
    have same : zeroBox (map (algebraMap (𝓞 K) K) Q) (m*B)=zeroBox G (m*B) := by
      rw [model]
      ext z
      simp [zeroBox,P,smul_eq_C_mul,u.ne_zero]
    rw [same] at result
    refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (transfer B one)).trans (result.2.trans ?_)⟩
    change k*(m*B)^p≤C*B^(p+η)
    rw [Real.mul_rpow mp.le bp.le,←mul_assoc]
    exact mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le one (by linarith))
      (Real.rpow_nonneg bp.le _) ((mul_pos kp (Real.rpow_pos_of_pos mp _)).le.trans (le_max_left ..))
  · have sub : atHeight (hypersurface F) B⊆S := fun x hx ↦ ⟨Set.mem_univ x,hx.2.trans (width.trans (le_of_not_ge active))⟩
    have pp : 0≤p+η := by dsimp only [p];linarith [show (10:ℝ)≤n by exact_mod_cast large]
    exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr (Set.ncard_le_ncard sub (atHeight_finite _ _))).trans
      ((le_max_right ..).trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans (le_max_right ..)) (Real.one_le_rpow one pp)))⟩

end DimensionGrowth
