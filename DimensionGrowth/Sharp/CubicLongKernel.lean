/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLinear
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.EffectiveQuotientWidthCount
public import DimensionGrowth.Sharp.EightWidth
public import DimensionGrowth.Sharp.LinearMargin
public import DimensionGrowth.Sharp.LightWeights
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanQuotient
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient
import Mathlib.Tactic

/-! Exact endpoint. Adapted from EffectiveQuotientWidthCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpFlag

theorem family (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (n m : ℕ) (hm : 1≤m) (hn : m+1<n)
    (μ : ℝ) (hμ : μ≤1)
    (U V : ℝ) (hu : 0≤U) (hv : 0≤V)
    (fullBudget : μ*U ≤ (n-(m+1):ℕ)) (linearBudget : μ*V ≤ (n-(m+1):ℕ)-1/200)
    (family : Poly K n → Prop)
    (split : ∀ (F : Poly K n) (G : Poly K (m+1)) (w : Vec ℝ (m+1))
      (L : Vec K n →ₗ[K] Vec K (m+1)), geoForm 3 F → family F → Function.Surjective L →
      (∀ x, eval x F = eval (L x) G) → G.IsHomogeneous 3 →
      effective G=m+1 → normalWeights G w → (∑ i,w i)≤U ∨
        ∃ p, G.degreeOf p=1 ∧ (∑ j ∈ Finset.univ.erase p,w j)≤V) :
    ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ effective F=m+1 ∧ family F ∧ coeffHeight F ≤ B^μ ∧
      shortFree F (M*B)) := by
  classical
  let t := n-(m+1)
  obtain ⟨A,hA,frames⟩ := quotientMonomials K n (m+1)
  obtain ⟨c,hc,minima⟩ := latticeMinima K n
  let D := c*A*A^U
  have unit : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hA.le)
    (Real.one_le_rpow hA.le hu)
  have ap := zero_lt_one.trans hA
  have estimate := SharpQuotient.linearCountSaved boxes latticeMinima resultantCount K n 0 t m hm
    (by dsimp [t]; omega) (A*A) (A^m*A^V) (by positivity)
  refine ⟨D+1,by linarith,?_⟩
  obtain ⟨C,hC,count⟩ := estimate 2 (1/200) (by norm_num)
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨rank,member,height,free⟩
  rw [add_zero]
  apply count F geo B hB
  obtain ⟨G,w,L,onto,values,weights,vertex,box⟩ := frames F geo rank
  have rankG := (surjectiveQuotient_effective L onto values).symm.trans rank
  have geoG := surjectiveQuotient_geoForm L onto geo values
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kernel : finrank K (LinearMap.ker L)=0+t := by dsimp [t]; omega
  have ht : 0<t := Nat.sub_pos_of_lt hn
  have big : 1≤B := by linarith
  have bp := zero_lt_one.trans_le big
  have lower := quotientKernel_firstMinimum_of_shortFree (A:=1) (B:=(D+1)*B) L values
    (by omega) (by simpa only [one_mul] using free) le_rfl (mul_nonneg (by linarith) bp.le)
  have long : B≤relMinimum (LinearMap.ker L) 1 :=
    (le_mul_of_one_le_left bp.le (by linarith : 1≤D+1)).trans lower
  rcases split F G w L geo member onto values geoG.1 rankG weights with light | ⟨p,degree,heavy⟩
  · have small := vertexMinimum_of_weightSum (LinearMap.ker L) kernel ht hc hA.le
      (Height.one_le_mulHeight _) big hu height light fullBudget (minima _).2.1 vertex
    change relMinimum (LinearMap.ker L) 1 ≤ D*B at small
    linarith [add_mul D 1 B]
  · exact ⟨G,L,p,_,onto,values,degree,kernel,long,box B big,
      SharpHeavy.linearWidths (t:=(t:ℝ)) (η:=1/200) p w hA.le (Height.one_le_mulHeight _) big hμ
        hv weights.1 height heavy linearBudget⟩


end DimensionGrowth.SharpFlag
namespace DimensionGrowth

def Claim.cubicLongKernel : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    (11 ≤ n → ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B))) ∧
    (13 ≤ n → ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ effective F=9 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)))

theorem Result.cubicLongKernel : Claim.cubicLongKernel := by
  intro K _ _ n
  constructor
  · intro hn
    have room : (3:ℝ) ≤ (n-(7+1):ℕ) := by exact_mod_cast (show 3 ≤ n-(7+1) by omega)
    refine SharpFlag.family boxesAndGrid_proved K n 7 (by decide) (by omega)
      (19/25) (by norm_num) (7/2) (7/2) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (fun F ↦ singularCodim F 3) ?_
    intro F G w L geo cod sur values hom rank weights
    exact sharpEightWidth hom rank weights (((surjectiveQuotient_singularGeometry L sur geo values).1 3).mp cod)
  intro hn
  have room : (4:ℝ) ≤ (n-(8+1):ℕ) := by exact_mod_cast (show 4 ≤ n-(8+1) by omega)
  simpa only [true_and] using SharpFlag.family boxesAndGrid_proved K n 8 (by decide) (by omega)
    (19/25) (by norm_num) (9/2) 5 (by norm_num) (by norm_num)
    (by linarith) (by linarith) (fun _ ↦ True)
    (fun _ G w _ _ _ _ _ ↦ nineVariableCubic_weightSplit)

end DimensionGrowth
