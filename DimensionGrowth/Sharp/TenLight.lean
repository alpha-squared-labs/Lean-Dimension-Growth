/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightDoubleBoundary
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLightPairCount
public import DimensionGrowth.Sharp.TenSquare
public import DimensionGrowth.Sharp.EightRegular
public import DimensionGrowth.Sharp.EightLinear
import Mathlib.Tactic

/-! Exact endpoint. Adapted from EightWeightLightPairCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpEight

open SharpHeavy

theorem tenLight (K : Type) [Field K] [NumberField K] {A : ℝ} (unit : 1≤A) :
    sharp K 10 (fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧
        let u := w ∘ Tuple.sort w
        u 0+2*u 4≤1 ∧ 2*u 1+u 5≤1 ∧ 50/19<∑ i : Fin 6,u (Fin.natAdd 2 i) ∧ u 6≤1/2) := by
  classical
  have linear := linearCoordinate boxesAndGrid_proved latticeMinima resultantCount K 10
    (by decide) unit (by norm_num : 0≤(21/8:ℝ)) (by norm_num)
  have regular := regularCount_of_parameterBudget boxesAndGrid_proved latticeMinima K unit
  have square := tenSquareCount boxesAndGrid_proved latticeMinima resultantCount K unit
  apply restrict (join linear (join regular square))
  rintro F B geo ⟨rank,cod,low,free,G,w,frame,four,three,outside,light⟩
  have ⟨L,sur,values,weights,_,_⟩ := frame
  let σ := Tuple.sort w
  let u := w ∘ σ
  let P := ∑ i : Fin 6,u (i.castAdd 2)
  have ord : Monotone u := Tuple.monotone_sort w
  have gg := surjectiveQuotient_geoForm L sur geo values
  have rk := (surjectiveQuotient_effective L sur values).symm.trans rank
  have eq : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have cg := (singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod
  have double := eightWeight_noDoubleBoundary gg cg weights
  change u 1+2*u 2≤1 at double
  change u 0+2*u 4≤1 at four
  change 2*u 1+u 5≤1 at three
  change u 6≤1/2 at light
  have u0 : 0≤u 0 := (weights.1 _).1
  have param : P≤17/8 := by
    dsimp only [P]
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    change u 0+u 1+u 2+u 3+u 4+u 5≤17/8
    linarith only [four,three,double,light,ord (by decide : (3:Fin 8)≤4),ord (by decide : (5:Fin 8)≤6)]
  have total : (∑ i,w i)=P+(u 6+u 7) := by
    rw [←Equiv.sum_comp σ w,Fin.sum_univ_add (a:=6) (b:=2),Fin.sum_univ_two]; rfl
  have erase (i : Fin 8) : (∑ j ∈ Finset.univ.erase (σ i),w j)+u i=P+(u 6+u 7) :=
    (Finset.univ.sum_erase_add w (Finset.mem_univ _)).trans total
  by_cases last : 1/2<u 7
  · refine Or.inl ⟨low,free,G,w,σ 7,frame,
      le_antisymm (heavyWeight_degreeOf_le_one weights last) (effective_degreeOf_pos rk _),?_⟩
    linarith only [param,light,erase 7]
  by_cases firstLinear : G.degreeOf (σ 6)=1
  · refine Or.inl ⟨low,free,G,w,σ 6,frame,firstLinear,?_⟩
    linarith only [param,le_of_not_gt last,erase 6]
  right
  have large : 1/3<u 6 := by
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add] at outside
    change 50/19<u 2+u 3+u 4+u 5+u 6+u 7 at outside
    linarith only [outside,le_of_not_gt last,ord (by decide : (2:Fin 8)≤6),ord (by decide : (3:Fin 8)≤6),
      ord (by decide : (4:Fin 8)≤6),ord (by decide : (5:Fin 8)≤6)]
  have binary (a) (ha : a∈G.support) : a (σ 6)+a (σ 7)≤2 := by
    let v (i : Fin 8) := (a i:ℝ)*w i
    have pair := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({σ 6,σ 7} : Finset (Fin 8)))
      (f:=v) (fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (weights.1 i).1)
    rw [Finset.sum_pair (σ.injective.ne (by decide))] at pair
    have bound : ((a (σ 6):ℝ)+a (σ 7))*u 6≤1 := by
      rw [add_mul]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ord (by decide : (6:Fin 8)≤7)) (Nat.cast_nonneg _))).trans
        (pair.trans (weights.2 a ha))
    by_contra! deg
    have three : (3:ℝ)≤(a (σ 6):ℝ)+a (σ 7) := by exact_mod_cast deg
    linarith only [bound,large,mul_le_mul_of_nonneg_right three (show 0≤u 6 from (weights.1 _).1)]
  have deg : G.degreeOf (σ 6)=2 := by
    have high : G.degreeOf (σ 6)≤2 := degreeOf_le_iff.mpr fun a ha ↦ (Nat.le_add_right ..).trans (binary a ha)
    have pos := effective_degreeOf_pos rk (σ 6)
    omega
  obtain ⟨q,dq,hom,model⟩ := cubicBinaryBlock_coefficients (m:=6) G σ gg.1.totalDegree_le binary
  have pivot := binaryBlock_square_ne_zero model deg
  by_cases disc : affineBinaryDiscriminant q=0
  · refine Or.inr ⟨rank,low,free,G,w,frame,?_,q,hom gg.1,model,pivot,disc⟩
    change 1+2*P-u 0≤21/4
    linarith only [param,u0]
  have normal : ¬singularCodim F 1 := by
    obtain ⟨i,di,hi⟩ := cod
    rintro ⟨j,dj,hj⟩
    have ij : i=j := by exact_mod_cast di.symm.trans dj
    omega
  have smooth := binaryBlockCritical_ne_zero geo normal G L sur values σ q model pivot disc
  exact Or.inl ⟨low,free,G,w,frame,param.trans (by norm_num),regularBinaryChart_of_model G σ rk q dq model pivot disc smooth⟩

end DimensionGrowth.SharpEight
