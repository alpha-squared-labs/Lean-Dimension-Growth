/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverFromResidues
public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldLinearDirectionCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicWeierstrassCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Passing from a geometrically integral affine chart to its homogeneous
cone costs one free scalar. The vectors outside the chart lie in a proper
hyperplane section. This uses only the affine estimate in the dimension of
the projective hypersurface. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem firstChart_openConeCard {k : Type} [Field k] [Fintype k] {n δ : ℕ}
    {F : Poly k (n+1)} (hom : F.IsHomogeneous δ) :
    {z : Vec k (n+1) | eval z F = 0 ∧ z 0 ≠ 0}.ncard ≤
      Fintype.card k * {y : Vec k n | eval y (firstChart (1:k) F) = 0}.ncard := by
  let U := {z : Vec k (n+1) | eval z F = 0 ∧ z 0 ≠ 0}
  let S := {y : Vec k n | eval y (firstChart (1:k) F) = 0}
  let norm (z : Vec k (n+1)) := (z 0)⁻¹ • Fin.tail z
  have coords (z) (nz : z 0 ≠ 0) : Fin.cons 1 (norm z) = (z 0)⁻¹ • z := by
    funext i
    cases i using Fin.cases with
    | zero => exact (inv_mul_cancel₀ nz).symm
    | succ i => rfl
  have image (z : U) : norm z.val ∈ S := by
    change eval (norm z.val) (firstChart 1 F) = 0
    rw [firstChart_eval,coords z.val z.property.2,hom.eval_smul,z.property.1,mul_zero]
  let mapPoint (z : U) : k × S := (z.val 0,⟨norm z.val,image z⟩)
  have inj : Function.Injective mapPoint := by
    intro z w eq
    have head : z.val 0 = w.val 0 := congrArg Prod.fst eq
    have rest : norm z.val = norm w.val := congrArg (fun a : k × S ↦ a.2.val) eq
    have all : (z.val 0)⁻¹ • z.val = (w.val 0)⁻¹ • w.val := by
      rw [←coords z.val z.property.2,←coords w.val w.property.2,rest]
    rw [head] at all
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero w.property.2) all)
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α:=k),Nat.card_coe_set_eq]
    using Nat.card_le_card_of_injective mapPoint inj

/-- A point estimate for affine hypersurfaces of dimension `n` gives the
point estimate for homogeneous cones of dimension `n+1`. The boundary
contributes only O(q^n), uniformly in the field and the equation. -/
theorem finiteFieldConeCount_of_chart (n δ : ℕ) (degree : 2 ≤ δ)
    (chartCount : finiteFieldHypersurfaceCountAt n δ) : finiteFieldConeCountAt (n+1) δ := by
  obtain ⟨c,q₀,cp,one,chart⟩ := chartCount
  obtain ⟨d,dp,boundary⟩ := finiteFieldProperIntersection_count (n+1) δ
  refine ⟨c+d,q₀,add_nonneg cp dp,one,?_⟩
  intro k _ _ large F geo q
  let ι := algebraMap k (Alg k)
  let P := firstChart (1:k) F
  have aff : geometric P = firstChart 1 (geometric F) := by
    change map ι (firstChart 1 F) = _
    rw [firstChart_map,map_one]; rfl
  have hom := geo.1.map ι
  have full := firstChart_degree_of_irreducible hom geo.2 degree
  have pd : P.totalDegree = δ := by
    have dg : (geometric P).totalDegree = δ := aff ▸ full
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using dg
  have ir : Irreducible (geometric P) := aff ▸ firstChart_irreducible hom geo.2 (by omega) full
  have fd : F.totalDegree = δ := geo.1.totalDegree (fun h ↦ geo.2.ne_zero (by simp [geometric,h]))
  let U := {x : Vec k (n+2) | eval x F = 0 ∧ x 0 ≠ 0}
  let E := {x : Vec k (n+2) | eval x F = 0 ∧ eval x (X 0) = 0}
  have cover : {x : Vec k (n+2) | eval x F = 0} ⊆ U ∪ E := by
    intro x hx
    by_cases zero : x 0 = 0
    · exact Or.inr ⟨hx,(eval_X (f:=x) _).trans zero⟩
    · exact Or.inl ⟨hx,zero⟩
  have bounds := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le U E)
  have qone : 1 ≤ q := one.trans large
  have qp : 0 < q := zero_lt_one.trans_le qone
  have ub : (U.ncard:ℝ) ≤ q*(q^n+c*q^((n:ℝ)-1/2)) := by
    apply le_trans ?_ (mul_le_mul_of_nonneg_left (chart k large P pd ir).2 qp.le)
    change (U.ncard:ℝ) ≤ (Fintype.card k:ℝ) * {y | eval y P = 0}.ncard
    exact_mod_cast firstChart_openConeCard geo.1
  have eb : (E.ncard:ℝ) ≤ d*q^n := by
    simpa only [Nat.add_sub_cancel] using (boundary k F (X 0) geo.2 fd.le (X_ne_zero _)
      (by rw [totalDegree_X,fd]; omega)).2
  have shift : q^(((n+1:ℕ):ℝ)-1/2) = q*q^((n:ℝ)-1/2) := by
    calc
      _ = q^((1:ℝ) + ((n:ℝ)-1/2)) := by push_cast; congr 1; ring
      _ = _ := by rw [Real.rpow_add qp,Real.rpow_one]
  have smaller : q^n ≤ q^(((n+1:ℕ):ℝ)-1/2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le qone
    push_cast
    linarith
  refine ⟨Set.toFinite _,(Nat.cast_le.mpr bounds).trans ?_⟩
  rw [Nat.cast_add]
  apply (add_le_add ub (eb.trans (mul_le_mul_of_nonneg_left smaller dp))).trans
  rw [shift,pow_succ]
  exact le_of_eq (by ring)

/-- The exact determinant cover in a fixed number field follows from the
finite-field estimate for affine hypersurfaces of the very same dimension. -/
theorem projectiveCoverAt_of_chartCount (K : Type) [Field K] [NumberField K]
    (e δ : ℕ) (dim : 1 ≤ e) (degree : 2 ≤ δ) (ff : finiteFieldHypersurfaceCountAt e δ) :
    projectiveCoverAt K e δ :=
  projectiveCoverAt_of_coneCount K e δ dim degree (finiteFieldConeCount_of_chart e δ degree ff)

/-- For plane projective cubics the remaining input to the height-sensitive
cover is the trace inequality for an ordinary Weierstrass equation. -/
theorem projectivePlaneCubicCover_of_Weierstrass (K : Type) [Field K] [NumberField K]
    (hasse : weierstrassTraceBound) : projectiveCoverAt K 1 3 := by
  apply projectiveCoverAt_of_chartCount K 1 3 (by decide) (by decide)
  simpa only [finiteFieldHypersurfaceCountAt,Nat.cast_one] using
    finiteFieldPlaneCubic_source_of_projectivelySmooth (finiteField_planeCubic_of_Weierstrass hasse)

end DimensionGrowth
