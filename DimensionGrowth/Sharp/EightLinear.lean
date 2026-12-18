/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.LinearQuotientCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLinear
public import DimensionGrowth.Sharp.StrictPadded
public import DimensionGrowth.Sharp.CubicSixfold
import Mathlib.Tactic

/-! Exact endpoint. Adapted from EightWeightLinear. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpEight
open SharpHeavy


theorem restrict {K : Type} [Field K] [NumberField K] {n : ℕ} {P Q : Family K n}
    (bound : sharp K n P) (sub : ∀ F B, geoForm 3 F → Q F B → P F B) : sharp K n Q := by
  obtain ⟨c,hc,proof⟩ := bound
  exact ⟨c,hc,fun F geo B hb h ↦ proof F geo B hb (sub F B geo h)⟩

theorem linearCoordinate (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] (n : ℕ) {A s : ℝ}
    (hn : 10 ≤ n) (hA : 1 ≤ A) (hs : 0 ≤ s) (cost : (19/25:ℝ)*s ≤ (n-8:ℕ)-1/200) :
    sharp K n (fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧
      ∃ (G : Poly K 8) (w : Vec ℝ 8) (p : Fin 8), quotientFrame F A G w ∧
        G.degreeOf p = 1 ∧ (∑ j ∈ Finset.univ.erase p, w j) ≤ s) := by
  classical
  let t := n-8
  have ht : 2 ≤ t := by dsimp [t]; omega
  have size : n = 0+t+(7+1) := by dsimp [t]; omega
  have ap := zero_lt_one.trans_le hA
  have linear := SharpQuotient.linearCountSaved boxes lattice lin K n 0 t 7 (by decide) size
    (A*A) (A^7*A^s) (by positivity)
  obtain ⟨C,hC,count⟩ := linear 2 (1/200) (by norm_num)
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨height,free,G,w,p,frame,deg,rest⟩
  obtain ⟨L,sur,values,weights,_,box⟩ := frame
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kernel : finrank K (LinearMap.ker L) = t := by omega
  have one : 1 ≤ B := by linarith
  have long := quotientKernel_firstMinimum_of_shortFree L values (by omega) free hA (zero_le_one.trans one)
  rw [add_zero]
  apply count F geo B hB
  refine ⟨G,L,p,fun i ↦ A*B*(A*coeffHeight F)^(w i),sur,values,deg,by simpa using kernel,long,box B one,?_⟩
  exact linearWidths (t := (t:ℝ)) (η := 1/200) p w hA (Height.one_le_mulHeight _) one (by norm_num : (19/25:ℝ) ≤ 1)
    hs weights.1 height rest cost

/-- The M > 1/2 branch of `Claim.eightWeightAlternatives` over every fixed number field. The
largest weight makes its coordinate linear in the actual quotient frame. -/
theorem heavy (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima) (lin : Claim.resultantCount)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hn : 10 ≤ n) (hA : 1 ≤ A) :
    sharp K n (fun F B ↦ effective F = 8 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧
        let M := Finset.univ.sup' Finset.univ_nonempty w
        1/2 < M ∧ (∑ i, w i)-M ≤ 5/2) := by
  classical
  have room : (2:ℝ) ≤ (n-8:ℕ) := by exact_mod_cast (show 2 ≤ n-8 by omega)
  apply restrict (linearCoordinate boxes lattice lin K n hn hA (by norm_num : (0:ℝ) ≤ 5/2)
    (by linarith))
  rintro F B _ ⟨rank,height,free,G,w,frame,heavy,budget⟩
  obtain ⟨p,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  obtain ⟨L,sur,values,weights,vertex,box⟩ := frame
  have hp : 1/2 < w p := by simpa only [eq] using heavy
  have rk := (surjectiveQuotient_effective L sur values).symm.trans rank
  refine ⟨height,free,G,w,p,⟨L,sur,values,weights,vertex,box⟩,le_antisymm (heavyWeight_degreeOf_le_one weights hp)
    (effective_degreeOf_pos rk p),?_⟩
  rw [eq] at budget
  linarith only [budget,Finset.univ.sum_erase_add w (Finset.mem_univ p)]


theorem rectangle
    (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K] (n : ℕ)
    {A s : ℝ} (hn : 10 ≤ n) (hA : 1 ≤ A) (hs : 0 ≤ s) (cost : (19/25:ℝ)*s ≤ (n-8:ℕ)) :
    sharp K n (fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧
      ∃ (G : Poly K 8) (w : Vec ℝ 8) (p : Fin 8), quotientFrame F A G w ∧
        (∀ i, w p ≤ w i) ∧ (∑ i, w i)-2*w p ≤ s) := by
  obtain ⟨c,hc,count⟩ := Result.cubicSixfold K
  have base : SharpFamily.estimate K 8 (fun _ _ ↦ True) := ⟨c,hc,fun F geo _ B hb ↦ count F geo B hb⟩
  apply restrict (paddedRectangle lattice K n 6 (by decide) (by omega) base hA hs cost)
  rintro F B _ ⟨height,free,G,w,p,frame,least,budget⟩
  have weights := frame.choose_spec.2.2.1
  refine ⟨height,free,G,w,w p,frame,(weights.1 p).1,(weights.1 p).2,?_⟩
  simpa only [max_eq_left (least _)] using budget

end DimensionGrowth.SharpEight
