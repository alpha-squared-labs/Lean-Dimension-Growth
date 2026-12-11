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

/-! In a short-free coefficient range, the vertex rank pays for either
the weight of the full quotient or the weights left after removing a
linear coordinate. Both alternatives count in the original box. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The width alternatives need only hold for quotients presenting a member
of the family in its original coordinates. -/
theorem effectiveQuotient_shortFree_familyAtHeight (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (n m : ℕ) (hm : 1≤m) (hn : m+1<n)
    (μ : ℝ) (hμ : μ≤1)
    (U V : ℝ) (hu : 0≤U) (hv : 0≤V)
    (fullBudget : μ*U ≤ (n-(m+1):ℕ)) (linearBudget : μ*V ≤ (n-(m+1):ℕ))
    (family : Poly K n → Prop)
    (split : ∀ (F : Poly K n) (G : Poly K (m+1)) (w : Vec ℝ (m+1))
      (L : Vec K n →ₗ[K] Vec K (m+1)), family F → Function.Surjective L →
      (∀ x, eval x F = eval (L x) G) → G.IsHomogeneous 3 →
      effective G=m+1 → normalWeights G w → (∑ i,w i)≤U ∨
        ∃ p, G.degreeOf p=1 ∧ (∑ j ∈ Finset.univ.erase p,w j)≤V) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=m+1 ∧ family F ∧ coeffHeight F ≤ B^μ ∧
      shortFree F (M*B)) := by
  classical
  let t := n-(m+1)
  obtain ⟨A,hA,frames⟩ := quotientMonomials K n (m+1)
  obtain ⟨c,hc,minima⟩ := latticeMinima K n
  let D := c*A*A^U
  have unit : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hA.le)
    (Real.one_le_rpow hA.le hu)
  have ap := zero_lt_one.trans hA
  have estimate := linearQuotientBox_count boxes latticeMinima resultantCount K n 0 t m hm
    (by dsimp [t]; omega) (A*A) (A^m*A^V) (by positivity)
  refine ⟨D+1,by linarith,?_⟩
  intro ε hε
  obtain ⟨C,hC,count⟩ := estimate ε hε
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨rank,member,height,free⟩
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
  rcases split F G w L member onto values geoG.1 rankG weights with light | ⟨p,degree,heavy⟩
  · have small := vertexMinimum_of_weightSum (LinearMap.ker L) kernel ht hc hA.le
      (Height.one_le_mulHeight _) big hu height light fullBudget (minima _).2.1 vertex
    change relMinimum (LinearMap.ker L) 1 ≤ D*B at small
    linarith [add_mul D 1 B]
  · exact ⟨G,L,p,_,onto,values,degree,kernel,long,box B big,
      weightedLinearQuotientWidths p w hA.le (Height.one_le_mulHeight _) big hμ
        hv weights.1 height heavy linearBudget⟩

/-- At coefficient height at most `B^μ`, the original vertex pays for
either width budget as soon as its dimension exceeds that budget times μ. -/
theorem effectiveQuotient_shortFree_atHeight (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (n m : ℕ) (hm : 1≤m) (hn : m+1<n)
    (μ : ℝ) (hμ : μ≤1)
    (U V : ℝ) (hu : 0≤U) (hv : 0≤V)
    (fullBudget : μ*U ≤ (n-(m+1):ℕ)) (linearBudget : μ*V ≤ (n-(m+1):ℕ))
    (split : ∀ (G : Poly K (m+1)) (w : Vec ℝ (m+1)), G.IsHomogeneous 3 →
      effective G=m+1 → normalWeights G w → (∑ i,w i)≤U ∨
        ∃ p, G.degreeOf p=1 ∧ (∑ j ∈ Finset.univ.erase p,w j)≤V) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=m+1 ∧ coeffHeight F ≤ B^μ ∧
      shortFree F (M*B)) := by
  simpa only [true_and] using effectiveQuotient_shortFree_familyAtHeight boxes K n m hm hn
    μ hμ U V hu hv fullBudget linearBudget (fun _ ↦ True) (fun _ G w _ _ _ _ ↦ split G w)

theorem effectiveQuotient_shortFree_of_weightSplit (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (n m : ℕ) (hm : 1≤m) (hn : m+1<n)
    (U V : ℝ) (hu : 0≤U) (hv : 0≤V)
    (fullBudget : (19/25:ℝ)*U ≤ (n-(m+1):ℕ)) (linearBudget : (19/25:ℝ)*V ≤ (n-(m+1):ℕ))
    (split : ∀ (G : Poly K (m+1)) (w : Vec ℝ (m+1)), G.IsHomogeneous 3 →
      effective G=m+1 → normalWeights G w → (∑ i,w i)≤U ∨
        ∃ p, G.degreeOf p=1 ∧ (∑ j ∈ Finset.univ.erase p,w j)≤V) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=m+1 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F (M*B)) :=
  effectiveQuotient_shortFree_atHeight boxes K n m hm hn (19/25) (by norm_num)
    U V hu hv fullBudget linearBudget split

end DimensionGrowth
