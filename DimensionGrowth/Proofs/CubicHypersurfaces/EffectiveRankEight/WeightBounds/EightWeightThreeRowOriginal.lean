/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightThreeRowFlag
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ThreeRowRankThreeFlagCount
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightDoubleBoundary
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairTransverseRanks
import Mathlib.Algebra.MvPolynomial.Funext

/-! In the two-heavy range where the first and third weights can occur
with the seventh, the first three rows cut out a rational codimension-three
span of height at most a constant times the 14/19 power of the coefficient height. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The flag comes from the actual three lightest rows of the given frame.
Pullback and extension preserve both this span and the transverse rank. -/
theorem eightWeight_threeRowOriginal (K : Type) [Field K] [NumberField K] (T : ℝ) (unit : 1≤T) :
    ∃ D≥(1:ℝ),∀ (F : Poly K 10) (G : Poly K 8) (w : Vec ℝ 8),
      geoForm 3 F → singularCodim F 3 → quotientFrame F T G w → let σ := Tuple.sort w; let u := w ∘ σ
      u 0+2*u 4≤1 → 2*u 1+u 5≤1 → 2*u 1+u 6≤1 → u 5≤1/2 → u 0+u 2+u 6≤1 →
      50/19<∑ i ∈ Finset.univ.erase (σ 7),w i →
      ∃ (W : Submodule K (Vec K 10)) (A H : Submodule (Alg K) (Vec (Alg K) 10)) (r : ℕ),
        finrank K W+3=10 ∧ planeHeight W≤D*(coeffHeight F)^(14/19:ℝ) ∧ normalFlag (geometric F) A (baseSpace W) H r ∧ 0<r ∧ r≤3 := by
  obtain ⟨D,du,price⟩ := sortedRows_ker_price K 10 8 3 (by decide) T (14/19) unit (by norm_num)
  refine ⟨D,du,?_⟩
  rintro F G w geo cod ⟨L,sur,values,weights,_,box⟩ σ u four five six light cross outside
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have g := surjectiveQuotient_geoForm L sur geo values
  have gc := (singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod
  have double := eightWeight_noDoubleBoundary g gc weights
  change u 1+2*u 2≤1 at double
  have ord : Monotone u := Tuple.monotone_sort w
  have total : (∑ i,w i)=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7 := by
    rw [←Equiv.sum_comp σ w];simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add];rfl
  have erase := Finset.univ.sum_erase_add w (Finset.mem_univ (σ 7))
  rw [total] at erase
  change (∑ i ∈ Finset.univ.erase (σ 7),w i)+u 7=_ at erase
  have pos : 0≤u 0 := (weights.1 _).1
  have budget : (∑ i : Fin 3,w (σ ⟨i.val,i.isLt.trans (by decide : 3<8)⟩))≤14/19 := by
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    change u 0+u 1+u 2≤14/19
    linarith only [double,four,six,light,cross,outside,erase,ord (by decide : (3:Fin 8)≤4),pos]
  have tangent : 1<u 1+2*u 3 := by linarith only [double,four,six,outside,erase,light,cross,pos]
  have high : 1<u 0+u 3+u 6 := by linarith only [outside,erase,double,five,light,ord (by decide : (4:Fin 8)≤5)]
  let W := (sortedRows L w 3 (by decide)).ker
  let P := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  let S := (sortedRows (LinearMap.id : Vec (Alg K) 8 →ₗ[Alg K] Vec (Alg K) 8) w 3 (by decide)).ker
  have onto : Function.Surjective P := geometricQuotient_surjective L sur
  have ground : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have ⟨dim,small⟩ := price F L w sur box budget
  change finrank K W+3=10 at dim
  have base : baseSpace W=S.comap P := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      change P (extendVec (algebraMap K (Alg K)) x)∈S
      rw [show P (extendVec (algebraMap K (Alg K)) x)=_ from geometricQuotient_extendVec L x]
      funext i
      exact (congrArg (algebraMap K (Alg K)) (congrFun (show sortedRows L w 3 (by decide) x=0 from hx) i)).trans (map_zero _)
    · let Z := sortedRows P w 3 (by decide)
      have z := Z.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (sortedRows_surjective P w 3 (by decide) onto),finrank_top,finrank_fin_fun,finrank_fin_fun] at z
      change finrank (Alg K) Z.ker≤finrank (Alg K) (baseSpace W)
      rw [baseSpace_finrank];omega
  have wg : normalWeights (geometric G) w := ⟨weights.1,fun a ha ↦ weights.2 a (by
    simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha)⟩
  obtain ⟨A,r,flag,le⟩ := eightWeight_threeRowFlag (g.1.map _) wg tangent high
  have up := normalFlag_surjectivePullback P onto flag
  change normalFlag (linearPullback P (geometric G)) (A.comap P) (S.comap P) _ r at up
  rw [←ground,←base] at up
  exact ⟨W,A.comap P,_,r,dim,small,up,normalFlag_transverseRank_positive geo.1 cod up (by rwa [baseSpace_finrank]),le⟩

end DimensionGrowth
