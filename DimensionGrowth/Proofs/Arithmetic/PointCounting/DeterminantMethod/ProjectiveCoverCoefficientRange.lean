/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
public import DimensionGrowth.Statements.Sources
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! The coefficient-height reduction for the global covering theorem.
Evaluation at balanced integral representatives either reconstructs the
equation to polynomial height or supplies a covering form of its own degree. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
namespace DimensionGrowth

/-- The height cutoff is fixed before the equation and the height ball.
The covering form can be chosen homogeneous of the same degree over the
original field; no choice of a principal coordinate ideal is necessary. -/
theorem projectiveCover_coefficientCases (K : Type) [Field K] [NumberField K] (n δ : ℕ) :
    ∃ E ≥ (1:ℝ), ∀ (F : Poly K n) (T : ℝ), F.IsHomogeneous δ → F ≠ 0 → 2 ≤ T →
      coeffHeight F ≤ T^E ∨ covering F T δ := by
  obtain ⟨c,hc,balance⟩ := balancedRepresentative K
  let M := max 1 c
  have hM : 1 ≤ M := le_max_left ..
  let t := (n+δ-1).choose δ - 1
  obtain ⟨D,_,model⟩ := supportedRelation_or_reconstruction K n δ t
  obtain ⟨E,hE,absorb⟩ := constant_times_power_bound (D*M^(δ*t)) ((δ*t : ℕ) : ℝ)
  refine ⟨E,hE,?_⟩
  intro F T hom nz hT
  have one : 1 ≤ T := by linarith
  have slots : F.support.card-1 ≤ t := Nat.sub_le_sub_right (homogeneousSupport_card hom) _
  rcases model (M*T) (one_le_mul_of_one_le_of_one_le hM one) F nz hom.totalDegree_le slots with
    ⟨G,support,_,proper,van⟩ | ⟨a,na,coeff⟩
  · right
    have hG : G.IsHomogeneous δ := fun _ nonzero ↦
      hom (mem_support_iff.mp (support (mem_support_iff.mpr nonzero)))
    refine ⟨δ,G,le_rfl,hG,fun dv ↦ proper (map_dvd (MvPolynomial.map (algebraMap K (Alg K))) dv),?_⟩
    intro p hp
    obtain ⟨b,nb,box⟩ := balance n p
    have size : c*p.mulHeight ≤ M*T := mul_le_mul (le_max_right ..) hp.2 p.mulHeight_pos.le
      (zero_le_one.trans hM)
    have on : b • p.rep ∈ zeroBox F (M*T) :=
      ⟨⟨box.1,fun i v ↦ (box.2 i v).trans size⟩,by
        rw [hom.eval_smul,show eval p.rep F = 0 from hp.1,mul_zero]⟩
    have zero := van _ on
    rw [hG.eval_smul] at zero
    exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ nb)
  · left
    have size : D*(M*T)^(δ*t) ≤ T^E := by
      rw [mul_pow,← mul_assoc]
      simpa only [Real.rpow_natCast] using absorb T hT
    have height := height_of_integralWidth (fun p : (a • F).support ↦ (a • F).coeff p.val)
      (Real.one_le_rpow one (zero_le_one.trans hE)) (fun p ↦
        ⟨(coeff p.val p.property).1,fun v ↦ ((coeff p.val p.property).2 v).trans size⟩)
    have equal : coeffHeight (a • F) = coeffHeight F := Finsupp.mulHeight_smul F.coeff na
    exact equal.symm.le.trans height

/-- The degree expression in Paredes--Sasyk at unit modulus. -/
def projectiveCoverCost (e δ : ℕ) (T h : ℝ) : ℝ :=
  let r := (δ:ℝ)^(1/(e:ℝ))
  1+Real.log (2*T)+T^(((e:ℝ)+1)/(e*r))*h^(-1/((e:ℝ)*δ*r))*(1+Real.log (2*h))

theorem projectiveCoverCost_one_le (e δ : ℕ) {T h : ℝ} (hT : 2 ≤ T) (hh : 1 ≤ h) :
    1 ≤ projectiveCoverCost e δ T h := by
  have Tlog : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
  have Hlog : 0 ≤ Real.log (2*h) := Real.log_nonneg (by linarith)
  have posT : 0 ≤ T := by linarith
  have posH : 0 ≤ h := by linarith
  dsimp only [projectiveCoverCost]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right Tlog) (by positivity)

/-- The remaining global determinant bound with the coefficient exponent
chosen before the hypersurface, over each fixed number field. -/
def boundedCoefficientProjectiveCover : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e δ : ℕ), 1 ≤ e → 2 ≤ δ →
    ∀ E ≥ (1:ℝ), ∃ C : ℝ, ∀ (F : Poly K (e+2)) (T : ℝ), geoForm δ F → 2 ≤ T →
      coeffHeight F ≤ T^E → covering F T (C*projectiveCoverCost e δ T (coeffHeight F))

/-- The full covering estimate with the field, dimension and degree fixed. -/
def projectiveCoverAt (K : Type) [Field K] [NumberField K] (e δ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (F : Poly K (e+2)) (T : ℝ), geoForm δ F → 2 ≤ T →
    covering F T (C*projectiveCoverCost e δ T (coeffHeight F))

theorem projectiveCoverAt_of_boundedCoefficients (K : Type) [Field K] [NumberField K] (e δ : ℕ)
    (bounded : ∀ E ≥ (1:ℝ), ∃ C : ℝ, ∀ (F : Poly K (e+2)) (T : ℝ), geoForm δ F → 2 ≤ T →
      coeffHeight F ≤ T^E → covering F T (C*projectiveCoverCost e δ T (coeffHeight F))) :
    projectiveCoverAt K e δ := by
  obtain ⟨E,hE,cases⟩ := projectiveCover_coefficientCases K (e+2) δ
  obtain ⟨C,low⟩ := bounded E hE
  let D := max (δ:ℝ) C
  refine ⟨D,?_⟩
  intro F T hf hT
  let A := projectiveCoverCost e δ T (coeffHeight F)
  change covering F T (D*A)
  have one : 1 ≤ A := projectiveCoverCost_one_le e δ hT (Height.one_le_mulHeight _)
  have proper : F ≠ 0 := fun hz ↦ hf.2.ne_zero (by simp [hz,geometric])
  rcases cases F T hf.1 proper hT with small | ⟨m,G,degree,rest⟩
  · obtain ⟨m,G,degree,rest⟩ := low F T hf hT small
    exact ⟨m,G,degree.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans one)),rest⟩
  · have ge : (δ:ℝ) ≤ D := le_max_left ..
    exact ⟨m,G,degree.trans (ge.trans (le_mul_of_one_le_right (Nat.cast_nonneg δ |>.trans ge) one)),rest⟩

/-- The polynomial-height restriction loses nothing in the precise
Paredes--Sasyk degree formula, with both logarithms kept. -/
theorem projectiveCover_of_boundedCoefficients (bounded : boundedCoefficientProjectiveCover) :
    Claim.globalProjectiveCover := fun K _ _ e δ he hδ ↦
  projectiveCoverAt_of_boundedCoefficients K e δ (bounded K e δ he hδ)

end DimensionGrowth
