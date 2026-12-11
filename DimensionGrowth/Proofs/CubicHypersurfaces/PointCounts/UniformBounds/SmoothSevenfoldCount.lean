/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothSevenfoldPrimeBox
public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ProjectiveCubicCoefficients
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicRestrictions
import Mathlib.Algebra.MvPolynomial.Funext

/-! The uniform smooth sevenfold bound over an arbitrary fixed number
field. One integral model supplies both reductions. The last transfer
uses projective integral representatives in the relative height. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

theorem smoothSevenfold_singularCone {K : Type} [Field K] [NumberField K] (F : Poly K 9)
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 8) : singularCone (geometric F)⊆{0} := by
  obtain ⟨d,dim,size⟩ := cod
  have : d=0 := by omega
  subst d
  intro x hx
  change x=0
  by_contra nz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  exact puncturedLine_positiveDim (singularCone (geometric F)) x i hi
    (fun a _ ↦ cubicSingular_smul (hom.map _) hx a) (Or.inr ⟨0,dim,le_rfl⟩)

/-- Evaluation-minor reconstruction either gives the count directly or
gives an integral equation with polynomially bounded coefficients and
the same original zero set. -/
theorem smoothSevenfold_uniformBox (good : Claim.goodReduction) (weil : Claim.smoothLeadingFormSum)
    (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ F : Poly K 9, geoForm 3 F →
      singularCone (geometric F)⊆{0} → CardBound (zeroBox F B) (C*B^(7:ℝ)) := by
  obtain ⟨v,rec⟩ := cubicCoefficient_reconstruction K 9
  let d := 3*((9+2).choose 3-1)
  obtain ⟨A,hA,absorb⟩ := constant_times_power_bound (max 1 v) d
  obtain ⟨c,cp,B₁,large⟩ := smoothSevenfold_integralLarge good weil K A hA
  refine ⟨max c v,cp.trans_le (le_max_left ..),max 2 B₁,?_⟩
  intro B high F geo smooth
  have two := (le_max_left ..).trans high
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have rp := Real.rpow_nonneg bp.le (7:ℝ)
  rcases rec B one F geo with counted|⟨a,na,coeff⟩
  · apply (show CardBound (zeroBox F B) (v*B^(7:ℝ)) from by norm_num at counted ⊢;exact counted).weaken
    exact mul_le_mul_of_nonneg_right (le_max_right ..) rp
  let G := a • F
  have gh : G.IsHomogeneous 3 := by
    change (a • F).IsHomogeneous 3
    rw [smul_eq_C_mul];exact geo.1.C_mul a
  have power : v*B^d≤B^A := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) v) (pow_nonneg bp.le _)).trans
    (by simpa only [Real.rpow_natCast] using absorb B two)
  have width : largeCoefficients G (B^A) := fun e he ↦ ⟨(coeff e he).1,fun z ↦ ((coeff e he).2 z).trans power⟩
  have height := Real.one_le_rpow one (zero_le_one.trans hA)
  obtain ⟨P,model,hom,_⟩ := integralFormModel G gh height width
  have eq (e) : (P.coeff e:K)=G.coeff e := by rw [←model,coeff_map]
  have all (e) : integralWidth (P.coeff e:K) (B^A) := by
    rw [eq]
    by_cases he : e∈G.support
    · exact width e he
    · rw [notMem_support_iff.mp he]
      exact ⟨isIntegral_zero,fun z ↦ by simp [finrank_pos.ne'];exact zero_le_one.trans height⟩
  have sg : singularCone (geometric (map (algebraMap (𝓞 K) K) P))⊆{0} := by
    rw [model]
    simpa [G,geometric,smul_eq_C_mul,singularCone,na] using smooth
  have result := large B ((le_max_right ..).trans high) P hom all sg
  have same : zeroBox (map (algebraMap (𝓞 K) K) P) B=zeroBox F B := by
    rw [model];ext x;simp [G,zeroBox,smul_eq_C_mul,na]
  rw [same] at result
  exact result.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) rp)

/-- The smooth cubic sevenfold count from quantitative good reduction and the smooth-leading-form
exponential-sum bound.

P. Deligne, *La conjecture de Weil. I* (1974), Theorem 8.4, pp. 302–303, for the smooth-block
exponential sums. -/
theorem smoothSevenfolds_of_goodReduction (good : Claim.goodReduction) (weil : Claim.smoothLeadingFormSum) :
    Claim.smoothSevenfolds := by
  intro K _ _
  obtain ⟨c,cp,B₀,box⟩ := smoothSevenfold_uniformBox good weil K
  let idCoord := LinearEquiv.refl K (Vec K 9)
  obtain ⟨M,hM,heights⟩ := projectiveBoxInCoordinates idCoord
  let A := max M B₀
  have ao : 1≤A := hM.trans (le_max_left ..)
  have ap := zero_lt_one.trans_le ao
  refine ⟨c*A^(7:ℝ),mul_pos cp (Real.rpow_pos_of_pos ap _),?_⟩
  intro F geo B two cod
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have wide := one_le_mul_of_one_le_of_one_le ao one
  have large : B₀≤A*B := (le_max_right M B₀).trans (le_mul_of_one_le_right ap.le one)
  have boxCount := box (A*B) large F geo (smoothSevenfold_singularCone F geo.1 cod)
  have eq : linearPullback idCoord.toLinearMap F=F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have height := heights F geo.1 B one
  rw [eq] at height
  have up : zeroBox F (M*B)⊆zeroBox F (A*B) := fun x hx ↦
    ⟨⟨hx.1.1,fun i v ↦ (hx.1.2 i v).trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩,hx.2⟩
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (height.trans (Set.ncard_le_ncard up boxCount.1))).trans (boxCount.2.trans_eq ?_)⟩
  rw [Real.mul_rpow ap.le bp.le]
  norm_num
  ring

end DimensionGrowth
