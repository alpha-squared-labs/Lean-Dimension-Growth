/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverSmoothPoints
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.MultiplicationMinors
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! An integral coefficient model for the projective determinant bound. With
relative archimedean widths bounded by a field constant times the projective
height, the content ideal has norm bounded by the same field constant. -/

@[expose] public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth

/-- The product of the archimedean coefficient maxima equals the
relative coefficient height times the norm of the actual content ideal. -/
theorem projectiveCoefficient_contentProduct {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) n) (nz : Q ≠ 0) :
    let F := MvPolynomial.map (algebraMap (𝓞 K) K) Q
    coeffHeight F * (affineCoefficientIdeal Q).absNorm =
      ∏ v : InfinitePlace K, (⨆ i : F.support, v (Q.coeff i.val : K))^v.mult := by
  classical
  let ι := algebraMap (𝓞 K) K
  let F := MvPolynomial.map ι Q
  have supp : F.support = Q.support := support_map_of_injective Q RingOfIntegers.coe_injective
  let z (i : F.support) := Q.coeff i.val
  obtain ⟨i,hi⟩ := support_nonempty.mpr nz
  let w : F.support := ⟨i,supp.symm ▸ hi⟩
  let _ : Nonempty F.support := ⟨w⟩
  have nonzero : z ≠ 0 := fun eq ↦ (mem_support_iff.mp hi) (congrFun eq w)
  have coeff (i : F.support) : (z i : K) = F.coeff i.val := (coeff_map ι Q i.val).symm
  have ideal : Ideal.span (Set.range z) = affineCoefficientIdeal Q := by
    apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span (Set.mem_range_self i.val)
    · rintro _ ⟨i,rfl⟩
      by_cases hi : i ∈ Q.support
      · exact Ideal.subset_span (Set.mem_range_self (f := z) ⟨i,supp.symm ▸ hi⟩)
      · rw [notMem_support_iff.mp hi]
        exact Ideal.zero_mem _
  have arch := integralTupleHeight z nonzero
  rw [funext coeff,ideal] at arch
  exact arch

/-- The content ideal and the relative projective coefficient height both
occur in the height identity for the supported coefficient tuple. -/
theorem projectiveCoefficient_contentWidth {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) n) (nz : Q ≠ 0) {A : ℝ} (hA : 1 ≤ A)
    (width : largeCoefficients (MvPolynomial.map (algebraMap (𝓞 K) K) Q) A) :
    coeffHeight (MvPolynomial.map (algebraMap (𝓞 K) K) Q) * (affineCoefficientIdeal Q).absNorm ≤ A := by
  classical
  let ι := algebraMap (𝓞 K) K
  let F := MvPolynomial.map ι Q
  have supp : F.support = Q.support := support_map_of_injective Q RingOfIntegers.coe_injective
  let z (i : F.support) := Q.coeff i.val
  obtain ⟨i,hi⟩ := support_nonempty.mpr nz
  let w : F.support := ⟨i,supp.symm ▸ hi⟩
  let _ : Nonempty F.support := ⟨w⟩
  have coeff (i : F.support) : (z i : K) = F.coeff i.val := (coeff_map ι Q i.val).symm
  let R := A^((finrank ℚ K : ℝ)⁻¹)
  have Rpos : 0 ≤ R := Real.rpow_nonneg (zero_le_one.trans hA) _
  have power : R^(finrank ℚ K) = A := Real.rpow_inv_natCast_pow (zero_le_one.trans hA) finrank_pos.ne'
  have atPlace (v : InfinitePlace K) : ⨆ i, v (z i : K) ≤ R := by
    apply ciSup_le
    intro i
    apply le_of_pow_le_pow_left₀ (finrank_pos (R := ℚ) (M := K)).ne' Rpos
    rw [power,coeff]
    exact (width i.val i.property).2 v
  have arch := projectiveCoefficient_contentProduct Q nz
  change coeffHeight F * (affineCoefficientIdeal Q).absNorm ≤ A
  calc
    _ = ∏ v : InfinitePlace K, (⨆ i, v (z i:K))^v.mult := arch
    _ ≤ ∏ v : InfinitePlace K, R^v.mult := Finset.prod_le_prod₀ (fun v _ ↦
      pow_nonneg ((apply_nonneg v (z w:K)).trans (Finite.le_ciSup (fun i ↦ v (z i:K)) w)) _) (fun v _ ↦
      pow_le_pow_left₀ ((apply_nonneg v (z w:K)).trans (Finite.le_ciSup (fun i ↦ v (z i:K)) w)) (atPlace v) _)
    _ = A := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,power]

/-- One scalar simultaneously bounds the integral coefficients and their
content, including nonprincipal coordinate ideals over the fixed field. -/
theorem projectiveCover_integralModel (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1:ℝ), ∀ {n δ : ℕ} (F : Poly K n), geoForm δ F →
      ∃ (Q : Poly (𝓞 K) n) (a : Kˣ), let g := MvPolynomial.map (algebraMap (𝓞 K) K) Q
        g = (a:K) • F ∧ Q.IsHomogeneous δ ∧ Irreducible (geometric g) ∧
        coeffHeight g = coeffHeight F ∧ largeCoefficients g (c*coeffHeight F) ∧
        ((affineCoefficientIdeal Q).absNorm:ℝ) ≤ c := by
  obtain ⟨c,one,balance⟩ := cubicFrame_balanceCoefficients K
  refine ⟨c,one,?_⟩
  intro n δ F form
  obtain ⟨a,width⟩ := balance n F
  let g := (a:K) • F
  have hh : 1 ≤ c*coeffHeight F := one_le_mul_of_one_le_of_one_le one (Height.one_le_mulHeight _)
  have hom : g.IsHomogeneous δ := by rw [show g = (a:K) • F from rfl,smul_eq_C_mul]; exact form.1.C_mul _
  obtain ⟨Q,eq,qhom,_⟩ := integralFormModel g hom hh width
  have irr : Irreducible (geometric g) := by
    simp only [g,geometric,smul_eq_C_mul,map_mul,MvPolynomial.map_C]
    exact (irreducible_isUnit_mul (a.isUnit.map (algebraMap K (Alg K)) |>.map C)).mpr form.2
  have nz : Q ≠ 0 := by
    rintro rfl
    rw [map_zero] at eq
    exact irr.ne_zero (by rw [←eq]; simp [geometric])
  have same : coeffHeight g = coeffHeight F := Finsupp.mulHeight_smul F.coeff a.ne_zero
  have size := projectiveCoefficient_contentWidth Q nz hh (eq ▸ width)
  rw [eq,same,mul_comm c] at size
  exact ⟨Q,a,eq,qhom,eq ▸ irr,eq ▸ same,eq ▸ width,
    le_of_mul_le_mul_left size (zero_lt_one.trans_le (Height.one_le_mulHeight _))⟩

/-- The smooth determinant estimate for integral equations, with uniform
bounds for their content norms and their actual coefficient widths. -/
def integralSmoothProjectiveCover : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e δ : ℕ), 1 ≤ e → 2 ≤ δ →
    ∀ E ≥ (1:ℝ), ∀ D ≥ (1:ℝ), ∃ C : ℝ, ∀ (Q : Poly (𝓞 K) (e+2)) (T : ℝ),
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      Q.IsHomogeneous δ → Irreducible (geometric f) → 2 ≤ T → largeCoefficients f (T^E) →
      ((affineCoefficientIdeal Q).absNorm : ℝ) ≤ D →
      smoothProjectiveCovering f T (C*projectiveCoverCost e δ T (coeffHeight f))

theorem projectiveCover_of_integralSmooth (integral : integralSmoothProjectiveCover) :
    Claim.globalProjectiveCover := by
  apply projectiveCover_of_boundedSmooth
  intro K _ _ e δ he hδ E hE
  obtain ⟨D,one,model⟩ := projectiveCover_integralModel K
  obtain ⟨A,hA,absorb⟩ := constant_times_power_bound D E
  obtain ⟨C,cover⟩ := integral K e δ he hδ A hA D one
  refine ⟨C,?_⟩
  intro F T form hT small
  obtain ⟨Q,a,repr,hom,irr,height,width,content⟩ := model F form
  let g := MvPolynomial.map (algebraMap (𝓞 K) K) Q
  have wid : largeCoefficients g (T^A) := by
    intro m hm
    exact ⟨(width m hm).1,fun v ↦ ((width m hm).2 v).trans
      ((mul_le_mul_of_nonneg_left small (zero_le_one.trans one)).trans (absorb T hT))⟩
  obtain ⟨m,G,deg,ghom,proper,points⟩ := cover Q T hom irr hT wid content
  rw [height] at deg
  refine ⟨m,G,deg,ghom,?_,?_⟩
  · intro dvd
    apply proper
    rw [repr,smul_eq_C_mul]
    exact (associated_unit_mul_left _ _ (a.isUnit.map MvPolynomial.C)).dvd_iff_dvd_left.mpr dvd
  · intro p hp
    apply points
    simpa only [repr,smul_eq_C_mul,hypersurface,singularCone,pderiv_C_mul,map_mul,eval_C,a.ne_zero,
      mul_eq_zero, false_or] using hp

end DimensionGrowth
