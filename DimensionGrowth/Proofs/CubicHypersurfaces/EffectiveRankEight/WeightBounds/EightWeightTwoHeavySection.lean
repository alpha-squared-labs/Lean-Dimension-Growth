/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.SortedWeightRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavySingularSpace
import Mathlib.Algebra.MvPolynomial.Funext

/-! Two coordinates of weight greater than a half enter the cubic jointly
linearly. When their two partials have the lightest coordinate as a common
factor, their original four-dimensional inverse image is an invariant section
with zero second differences. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Two vectors supported in weights greater than a half cannot occur
together in a cubic monomial of normalized weight at most one. -/
theorem sortedRows_kernel_singular_of_half {K : Type} [Field K] [NumberField K] {n s m : ℕ} (hm : m<s)
    {F : Poly K n} {G : Poly K s} {w : Vec ℝ s} (L : Vec K n →ₗ[K] Vec K s) (sur : Function.Surjective L)
    (geo : geoForm 3 F) (values : ∀ x,eval x F=eval (L x) G) (weights : normalWeights G w)
    (high : 1/2<w (Tuple.sort w ⟨m,hm⟩)) : ((sortedRows L w m hm).ker:Set _)⊆singularCone F := by
  let t := w (Tuple.sort w ⟨m,hm⟩)
  have g := surjectiveQuotient_geoForm L sur geo values
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  rw [eq,singularCone_surjectivePullback L sur]
  intro x hx
  have supp : supportedAtWeight w t (L x) := sortedWeight_support w (L x) _ fun j hj ↦
    congrFun (show sortedRows L w m hm x=0 from hx) ⟨j.val,hj⟩
  change 1/2<t at high
  refine ⟨weightedCubic_vanish g.1 weights supp (by linarith only [high]),fun j ↦ ?_⟩
  have axis : supportedAtWeight w 0 (Pi.single j (1:K)) := fun i _ ↦ (weights.1 i).1
  simpa only [single_one_dotProduct,gradientAt] using weightedPolar_vanish g.1 weights axis supp (by linarith only [high])

/-- At the upper coefficient cutoff both heavy directions are counted when
their partials vanish on the hyperplane of the lightest row. -/
theorem eightWeight_twoHeavyInvariant (K : Type) [Field K] [NumberField K] {A : ℝ} (one : 1≤A) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧ let u := w ∘ Tuple.sort w
        u 0+2*u 4≤1 ∧ 2*u 1+u 5≤1 ∧ 1/2<u 6 ∧ 1<2*u 1+u 6) := by
  obtain ⟨D,du,price⟩ := sortedRows_ker_price K 10 8 6 (by decide) A (5/2) one (by norm_num)
  obtain ⟨M,mu,points⟩ := linearSection_pair_shortFree K 10 (by decide) D du
  refine ⟨M,mu,fun ε ep ↦ ?_⟩
  obtain ⟨c,cp,count⟩ := points ε ep
  refine ⟨c,cp,?_⟩
  rintro F geo B two ⟨height,free,G,w,⟨L,sur,values,weights,_,box⟩,four,five,high,common⟩
  apply count F geo B two
  let u := w ∘ Tuple.sort w
  have ord : Monotone u := Tuple.monotone_sort w
  change u 0+2*u 4≤1 at four
  change 2*u 1+u 5≤1 at five
  have budget : (∑ i : Fin 6,w (Tuple.sort w ⟨i.val,i.isLt.trans (by decide : 6<8)⟩))≤5/2 := by
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    change u 0+u 1+u 2+u 3+u 4+u 5≤5/2
    have pos : 0≤u 0 := (weights.1 _).1
    have cap : u 5≤1 := (weights.1 _).2
    linarith only [four,five,pos,cap,ord (by decide : (2:Fin 8)≤4),ord (by decide : (3:Fin 8)≤4)]
  let E := (sortedRows L w 6 (by decide)).ker
  have ⟨dim,small⟩ := price F L w sur box budget
  have dimE : finrank K E=4 := by change finrank K E+6=10 at dim;omega
  have inv := sortedRows_invariantSection (s:=6) (m:=6) (by decide) (by decide) F G w L sur geo values weights common
  have sing := sortedRows_kernel_singular_of_half (m:=6) (by decide) L sur geo values weights high
  have hf : 1≤coeffHeight F := Height.one_le_mulHeight _
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  refine ⟨⟨_,E,inv,fun x v t hv ht ↦ singularSubspace_secondDifference geo.1 sing x v t hv ht,by omega,?_⟩,free⟩
  apply small.trans
  rw [dimE]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans du)
  calc (coeffHeight F)^(5/2:ℝ) ≤ (B^(19/25:ℝ))^(5/2:ℝ) := Real.rpow_le_rpow (zero_le_one.trans hf) height (by norm_num)
       _ = B^((19/25:ℝ)*(5/2)) := (Real.rpow_mul bp.le ..).symm
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le bo (by norm_num)

end DimensionGrowth
