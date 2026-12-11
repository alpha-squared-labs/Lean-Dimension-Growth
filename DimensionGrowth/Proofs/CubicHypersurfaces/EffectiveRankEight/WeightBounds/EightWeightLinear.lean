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

/-! The heavy-variable alternative in the count for codimension-two spans of maximal singular
components on the actual quotient frame. All directions of its kernel are long. Deleting the
linear coordinate leaves seven sides with total weight at most five halves. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Any vector in the kernel of a quotient presentation annihilates
the original cubic by directional differentiation. Short-freeness of F
therefore controls the first minimum of this very kernel. -/
theorem quotientKernel_firstMinimum_of_shortFree {K : Type} [Field K] [NumberField K] {n m : ℕ}
    {F : Poly K n} {G : Poly K m} {A B : ℝ} (L : Vec K n →ₗ[K] Vec K m)
    (values : ∀ x, eval x F = eval (L x) G) (posRank : 1 ≤ finrank K (LinearMap.ker L))
    (free : shortFree F (A*B)) (factor : 1 ≤ A) (width : 0 ≤ B) :
    B ≤ relMinimum (LinearMap.ker L) 1 := by
  have eq : F = linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback ..).symm
  have ker : (LinearMap.ker L : Set _) ⊆ vertex F := by
    intro x hx
    change polar F x = 0
    rw [eq,polar_linearPullback,LinearMap.mem_ker.mp hx,show polar G 0 = 0 by simp [polar],map_zero]
  have empty : integralBoxSpan (LinearMap.ker L) B = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    intro x hx
    exact free x ⟨ker hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (le_mul_of_one_le_left width factor)⟩
  by_contra! short
  have bad := rank_of_relMinimum_lt (LinearMap.ker L) posRank short
  simp [empty] at bad

/-- A coordinate which is linear in the cubic can be omitted from the
width budget, provided its remaining cost fits the long kernel. -/
theorem eightWeight_linearCoordinate (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] (n : ℕ) {A s : ℝ}
    (hn : 10 ≤ n) (hA : 1 ≤ A) (hs : 0 ≤ s) (cost : (19/25:ℝ)*s ≤ (n-8:ℕ)) :
    withEpsilon K n (fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧
      ∃ (G : Poly K 8) (w : Vec ℝ 8) (p : Fin 8), quotientFrame F A G w ∧
        G.degreeOf p = 1 ∧ (∑ j ∈ Finset.univ.erase p, w j) ≤ s) := by
  classical
  let t := n-8
  have ht : 2 ≤ t := by dsimp [t]; omega
  have size : n = 0+t+(7+1) := by dsimp [t]; omega
  have ap := zero_lt_one.trans_le hA
  have linear := linearQuotientBox_count boxes lattice lin K n 0 t 7 (by decide) size
    (A*A) (A^7*A^s) (by positivity)
  intro η he
  obtain ⟨C,hC,count⟩ := linear η he
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨height,free,G,w,p,frame,deg,rest⟩
  obtain ⟨L,sur,values,weights,_,box⟩ := frame
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kernel : finrank K (LinearMap.ker L) = t := by omega
  have one : 1 ≤ B := by linarith
  have long := quotientKernel_firstMinimum_of_shortFree L values (by omega) free hA (zero_le_one.trans one)
  apply count F geo B hB
  refine ⟨G,L,p,fun i ↦ A*B*(A*coeffHeight F)^(w i),sur,values,deg,by simpa using kernel,long,box B one,?_⟩
  exact weightedLinearQuotientWidths p w hA (Height.one_le_mulHeight _) one (by norm_num : (19/25:ℝ) ≤ 1)
    hs weights.1 height rest cost

/-- The M > 1/2 branch of `Claim.eightWeightAlternatives` over every fixed number field. The
largest weight makes its coordinate linear in the actual quotient frame. -/
theorem eightWeight_heavy (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima) (lin : Claim.resultantCount)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hn : 10 ≤ n) (hA : 1 ≤ A) :
    withEpsilon K n (fun F B ↦ effective F = 8 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧
        let M := Finset.univ.sup' Finset.univ_nonempty w
        1/2 < M ∧ (∑ i, w i)-M ≤ 5/2) := by
  classical
  have room : (2:ℝ) ≤ (n-8:ℕ) := by exact_mod_cast (show 2 ≤ n-8 by omega)
  apply (eightWeight_linearCoordinate boxes lattice lin K n hn hA (by norm_num : (0:ℝ) ≤ 5/2)
    ((by norm_num : (19/25:ℝ)*(5/2) ≤ 2).trans room)).monoFamily
  rintro F B _ ⟨rank,height,free,G,w,frame,heavy,budget⟩
  obtain ⟨p,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  obtain ⟨L,sur,values,weights,vertex,box⟩ := frame
  have hp : 1/2 < w p := by simpa only [eq] using heavy
  have rk := (surjectiveQuotient_effective L sur values).symm.trans rank
  refine ⟨height,free,G,w,p,⟨L,sur,values,weights,vertex,box⟩,le_antisymm (heavyWeight_degreeOf_le_one weights hp)
    (effective_degreeOf_pos rk p),?_⟩
  rw [eq] at budget
  linarith only [budget,Finset.univ.sum_erase_add w (Finset.mem_univ p)]

end DimensionGrowth
