/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenThreeHeavy
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LowPolarSingularSpaceCount
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenBinaryClasses

/-! Three heavy directions give an original singular four-space of height
O(B²). Both a finite projective low-rank locus and a polar system of maximum
rank two give the full projective estimate at this height. -/
public noncomputable section
open Module
namespace DimensionGrowth

@[expose] def fiveSingleLineTenMixedRemaining (K : Type) [Field K] [NumberField K] (A D M : ℝ)
  : Family K 10 :=
  fun F B ↦ fiveSingleLineTenThreeHeavyRemaining K A D M F B ∧
    ∀ (G : Poly K 9) (w : Vec ℝ 9) (L : Vec K 10 →ₗ[K] Vec K 9), Function.Surjective L →
      (∀ x,MvPolynomial.eval x F=MvPolynomial.eval (L x) G) → normalWeights G w →
      (∀ b≥(1:ℝ),L '' integralBox K 10 b⊆rectBox (fun i ↦ A*b*(A*coeffHeight F)^(w i))) →
      1<w (Tuple.sort w 0)+2*w (Tuple.sort w 6) → w (Tuple.sort w 0)+2*w (Tuple.sort w 5)≤1 →
      let S := (sortedRows L w 6 (by decide)).ker
      (∃ h∈S,3≤(hessian F h).rank) ∧ ¬finiteProjectiveLowPolars F S

theorem fiveSingleLineFinite_ten_iff_mixedPolars (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 10 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 10 (fiveSingleLineTenMixedRemaining K A D M) := by
  rw [fiveSingleLineFinite_ten_iff_threeHeavy]
  constructor
  · intro all A au D du
    obtain ⟨M,mu,points⟩ := all A au D du
    exact ⟨M,mu,points.monoFamily fun _ _ _ h ↦ h.1⟩
  intro all A au D du
  obtain ⟨E,eu,price⟩ := sortedRows_ker_price K 10 9 6 (by decide) A (5/2) au (by norm_num)
  obtain ⟨V,vu,low⟩ := lowPolarSpace_projective K 10 4 (by decide) (by decide) E eu
  obtain ⟨T,_,finite⟩ := finiteProjectiveLowPolars_projective K 10 6 (by decide) E eu
  obtain ⟨R,_,rest⟩ := all A au D du
  let M := max V (max T R)
  refine ⟨M,vu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,points⟩ := (low.union (finite.union rest)) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨⟨cod,model,lower,upper,free,four⟩,five,finiteFive,frames⟩
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have coeff := upper.le.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num :
    (19/25:ℝ)≤1)).trans_eq (Real.rpow_one B))
  have shrink {r : ℝ} (le : r≤M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right le bp.le)⟩
  apply points F geo B two
  by_cases bad : ∃ S : Submodule K (Vec K 10), finrank K S=4 ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤E*B^2 ∧ (finiteProjectiveLowPolars F S ∨ ∀ h∈S,(hessian F h).rank≤2)
  · obtain ⟨S,dim,sing,price,fin|small⟩ := bad
    · exact Or.inr (Or.inl ⟨shrink ((le_max_left ..).trans (le_max_right ..)),S,by omega,sing,
        by convert price using 2 <;> norm_num,fin⟩)
    obtain ⟨Q,forms,_,gen,_,_⟩ := (show singleLineRankOneModel 5 F from model)
    have eff := genericallyFiniteNormal_effective geo.1 Q forms gen
    exact Or.inl ⟨cod,coeff,shrink (le_max_left ..),S,dim,sing,price,by convert price using 2 <;>
      norm_num,
      small,normalFlag_radical_rankTwo geo.1 S (by omega)⟩
  refine Or.inr (Or.inr ⟨⟨⟨cod,model,lower,upper,shrink
    ((le_max_right ..).trans (le_max_right ..)),four⟩,five,finiteFive,frames⟩,?_⟩)
  intro G w L sur val weights box heavy light S
  obtain ⟨dim,height⟩ := price F L w sur box (elevenThreeHeavy_prefixCost (weights.1 _).1 light)
  have sd : finrank K S=4 := by change finrank K S+6=10 at dim;omega
  have sing := nineVariable_sortedRows_singular (m:=6) (by decide) L sur geo val weights heavy
  have fits : planeHeight S≤E*B^2 := height.trans (mul_le_mul_of_nonneg_left (by
    calc (coeffHeight F)^(5/2:ℝ) ≤ (B^(19/25:ℝ))^(5/2:ℝ) :=
      Real.rpow_le_rpow (Height.mulHeight_pos _).le upper.le (by norm_num)
         _ ≤ B^2 := by rw [←Real.rpow_mul bp.le,←Real.rpow_two];exact
           Real.rpow_le_rpow_of_exponent_le bo (by norm_num))
    (zero_le_one.trans eu))
  constructor
  · by_contra! nowhere
    exact bad ⟨S,sd,sing,fits,Or.inr fun h hh ↦ by have := nowhere h hh;omega⟩
  · exact fun fin ↦ bad ⟨S,sd,sing,fits,Or.inl fin⟩

end DimensionGrowth
