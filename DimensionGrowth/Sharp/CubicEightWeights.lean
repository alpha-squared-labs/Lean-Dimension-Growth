/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightRegularFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightSquareCount

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightCount
public import DimensionGrowth.Sharp.EightLinear
public import DimensionGrowth.Sharp.EightRegular
public import DimensionGrowth.Sharp.EightSquare
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import Mathlib.Tactic

/-! Exact endpoint. Adapted from EightWeightCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpEight
open SharpHeavy

theorem strictBlock {k : Type} [Field k] {G : Poly k 8} {w : Vec ℝ 8}
    (geo : geoForm 3 G) (rank : effective G = 8) (weights : normalWeights G w)
    (light : w (Tuple.sort w 7) ≤ 1/2) (sum : (∑ i, w i) ≤ 3)
    (outside : 50/19 < (∑ i, w i)-2*w (Tuple.sort w 0))
    (linear : ∀ p, G.degreeOf p = 1 → 21/8 < ∑ j ∈ Finset.univ.erase p, w j) :
    eightWeightBinaryBlock G w := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  let W := ∑ i, w i
  have sorted : Monotone u := Tuple.monotone_sort w
  have total : W = u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7 := by
    dsimp only [W]; rw [← Equiv.sum_comp σ w]
    iterate 4 rw [Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_four]; rfl
  change u 7 ≤ 1/2 at light
  change 50/19 < W-2*u 0 at outside
  change W ≤ 3 at sum
  have l0 : 0 ≤ u 0 := (weights.1 _).1
  have s1 : u 1 ≤ u 6 := sorted (by decide : (1:Fin 8) ≤ 6)
  have s2 : u 2 ≤ u 6 := sorted (by decide : (2:Fin 8) ≤ 6)
  have s3 : u 3 ≤ u 6 := sorted (by decide : (3:Fin 8) ≤ 6)
  have s4 : u 4 ≤ u 6 := sorted (by decide : (4:Fin 8) ≤ 6)
  have s5 : u 5 ≤ u 6 := sorted (by decide : (5:Fin 8) ≤ 6)
  have s7 : u 6 ≤ u 7 := sorted (by decide : (6:Fin 8) ≤ 7)
  have large : 1/3 < u 6 := by linarith
  have small : u 1 ≤ 1/3 := eightWeight_secondSmallest geo weights
  have binary (a) (ha : a ∈ G.support) : a (σ 6)+a (σ 7) ≤ 2 := by
    let v (i : Fin 8) := (a i:ℝ)*w i
    have pair := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({σ 6,σ 7} : Finset (Fin 8)))
      (f := v) (fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (weights.1 i).1)
    rw [Finset.sum_pair (σ.injective.ne (by decide))] at pair
    have both : ((a (σ 6):ℝ)+a (σ 7))*u 6 ≤ 1 := calc
      _ ≤ v (σ 6)+v (σ 7) := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left s7 (Nat.cast_nonneg _))
      _ ≤ _ := pair.trans (weights.2 a ha)
    by_contra! three
    have n3 : (3:ℝ) ≤ (a (σ 6):ℝ)+a (σ 7) := by exact_mod_cast three
    linarith [mul_le_mul_of_nonneg_right n3 (show 0 ≤ u 6 from (weights.1 _).1)]
  have deg (i : Fin 8) (hi : i = 6 ∨ i = 7) : G.degreeOf (σ i) = 2 := by
    have upper : G.degreeOf (σ i) ≤ 2 := degreeOf_le_iff.mpr fun a ha ↦ by
      rcases hi with rfl | rfl <;> have := binary a ha <;> omega
    have notLinear : G.degreeOf (σ i) ≠ 1 := by
      intro lone
      have h := linear (σ i) lone
      have erase : (∑ j ∈ Finset.univ.erase (σ i), w j)+u i = W := Finset.univ.sum_erase_add w (Finset.mem_univ _)
      rcases hi with rfl | rfl <;> linarith
    have pos := effective_degreeOf_pos rank (σ i)
    omega
  exact ⟨light,sum,outside,small,large,deg 6 (Or.inl rfl),deg 7 (Or.inr rfl),binary,by linarith,by linarith⟩


theorem tenCount (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 ≤ A) :
    sharp K 10 (eightWeightTenBinary A) := by
  apply restrict (join (regularCount boxes lattice K hA) (squareCount boxes lattice lin K hA))
  rintro F B geo ⟨rank,normal,low,free,G,w,frame,block⟩
  have ⟨L,sur,values,_⟩ := frame
  let σ := Tuple.sort w
  have geoG := surjectiveQuotient_geoForm L sur geo values
  have rankG := (surjectiveQuotient_effective L sur values).symm.trans rank
  have binary := block.2.2.2.2.2.2.2.1
  have degree := block.2.2.2.2.2.1
  obtain ⟨q,dq,hom,model⟩ := cubicBinaryBlock_coefficients (m := 6) G σ geoG.1.totalDegree_le binary
  have pivot := binaryBlock_square_ne_zero model degree
  by_cases hd : affineBinaryDiscriminant q = 0
  · exact Or.inr ⟨rank,low,free,G,w,frame,block,q,hom geoG.1,model,pivot,hd⟩
  · have hm := binaryBlockCritical_ne_zero geo normal G L sur values σ q model pivot hd
    exact Or.inl ⟨low,free,G,w,frame,block,regularBinaryChart_of_model G σ rankG q dq model pivot hd hm⟩


theorem aboveTen (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (above : 11 ≤ n) (hA : 1 ≤ A) :
    sharp K n (fun F B ↦ effective F = 8 ∧ ¬singularCodim F 1 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8),
      quotientFrame F A G w ∧ let M := Finset.univ.sup' Finset.univ_nonempty w; let W := ∑ i,w i
      (1/2 < M ∧ W-M ≤ 5/2) ∨ (M ≤ 1/2 ∧ W ≤ 3)) := by
  classical
  have hn : 10 ≤ n := by omega
  have room : (3:ℝ) ≤ (n-8:ℕ) := by exact_mod_cast (show 3 ≤ n-8 by omega)
  have box := rectangle lattice K n hn hA (by norm_num : (0:ℝ) ≤ 3)
    ((by norm_num : (19/25:ℝ)*3 ≤ 3).trans room)
  apply restrict (join (heavy boxes lattice lin K n A hn hA) box)
  rintro F B geo ⟨rank,_,height,free,G,w,frame,cases⟩
  rcases cases with h | ⟨_,sum⟩
  · exact Or.inl ⟨rank,height,free,G,w,frame,h⟩
  obtain ⟨p,_,least⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
  have nonneg : 0 ≤ w p := (frame.choose_spec.2.2.1.1 p).1
  exact Or.inr ⟨height,free,G,w,p,frame,fun i ↦ least _ (Finset.mem_univ i),by linarith⟩

end DimensionGrowth.SharpEight

namespace DimensionGrowth
open SharpEight SharpHeavy

def Claim.cubicEightWeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ), 10 ≤ n → 1 ≤ A →
    sharp K n (fun F B ↦ effective F = 8 ∧ ¬singularCodim F 1 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8),
      quotientFrame F A G w ∧ let M := Finset.univ.sup' Finset.univ_nonempty w; let W := ∑ i, w i
      (1/2 < M ∧ W-M ≤ 5/2) ∨ (M ≤ 1/2 ∧ W ≤ 3))

theorem SharpEight.alternatives (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount)
    : Claim.cubicEightWeights := by
  classical
  intro K _ _ n A hn hA
  by_cases above : 11 ≤ n
  · exact aboveTen boxes lattice lin K n A above hA
  have eq : n = 10 := by omega
  subst n
  have cost : (19/25:ℝ)*(50/19) ≤ (10-8:ℕ) := by norm_num
  have heavy := heavy boxes lattice lin K 10 A hn hA
  have linear := linearCoordinate boxes lattice lin K 10 hn hA (by norm_num : (0:ℝ) ≤ 21/8) (by norm_num)
  have rectangle := rectangle lattice K 10 hn hA (by norm_num : (0:ℝ) ≤ 50/19) cost
  apply restrict (join heavy (join linear (join rectangle (tenCount boxes lattice lin K A hA))))
  rintro F B geo ⟨rank,normal,height,free,G,w,frame,cases⟩
  rcases cases with h | ⟨light,sum⟩
  · exact Or.inl ⟨rank,height,free,G,w,frame,h⟩
  right
  by_cases affordable : ∃ p, G.degreeOf p = 1 ∧ (∑ j ∈ Finset.univ.erase p,w j) ≤ 21/8
  · obtain ⟨p,hp,budget⟩ := affordable
    exact Or.inl ⟨height,free,G,w,p,frame,hp,budget⟩
  right
  let σ := Tuple.sort w
  by_cases budget : (∑ i,w i)-2*w (σ 0) ≤ 50/19
  · refine Or.inl ⟨height,free,G,w,σ 0,frame,?_,budget⟩
    intro i
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,σ] using Tuple.monotone_sort w (Fin.zero_le (σ.symm i))
  refine Or.inr ⟨rank,normal,height,free,G,w,frame,?_⟩
  obtain ⟨L,sur,values,weights,_,_⟩ := frame
  apply strictBlock (surjectiveQuotient_geoForm L sur geo values)
    ((surjectiveQuotient_effective L sur values).symm.trans rank) weights
    ((Finset.le_sup' w (Finset.mem_univ (σ 7))).trans light) sum (lt_of_not_ge budget)
  exact fun p hp ↦ lt_of_not_ge (fun cap ↦ affordable ⟨p,hp,cap⟩)


theorem Result.cubicEightWeights : Claim.cubicEightWeights :=
  SharpEight.alternatives boxesAndGrid_proved DimensionGrowth.latticeMinima DimensionGrowth.resultantCount

end DimensionGrowth
