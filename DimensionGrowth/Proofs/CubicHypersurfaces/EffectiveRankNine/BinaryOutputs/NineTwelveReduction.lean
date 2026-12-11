/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineLightQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights

/-! The residual twelve-coordinate family in the nine-variable estimate.
The frame constant and the short-vector dilation precede the equation. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A twelve-coordinate nine-dimensional quotient remaining after the
short-vector and linear-variable bounds. The largest variable is linear,
and removing any linear variable still costs more than three long sides. -/
def nineHeavyQuotientFrame {K : Type} [Field K] [NumberField K] (F : Poly K 12) (A : ℝ) : Prop :=
  ∃ (G : Poly K 9) (w : Vec ℝ 9) (p : Fin 9), quotientFrame F A G w ∧
    (∀ i, w i ≤ w p) ∧ 1/2 < w p ∧ G.degreeOf p=1 ∧
    ∀ j, G.degreeOf j=1 → 75/19 < ∑ i ∈ Finset.univ.erase j, w i

/-- For any family of nine-effective-variable cubics it suffices in twelve
coordinates to count the indicated heavy frames. In particular P can
retain the original descended positive flag and the Hessian exclusions. -/
theorem nineVariable_twelve_of_heavyFrames (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (P : Family K 12)
    (remaining : ∀ A > (1:ℝ), ∃ M ≥ (1:ℝ), withEpsilon K 12 (fun F B ↦ P F B ∧ effective F=9 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ nineHeavyQuotientFrame F A)) :
    ∃ M ≥ (1:ℝ), withEpsilon K 12 (fun F B ↦ P F B ∧ effective F=9 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  classical
  obtain ⟨A,hA,frames⟩ := quotientMonomials K 12 9
  obtain ⟨b,hb,cheap⟩ := nineVariable_twelveAffordableFrames boxes K A hA.le
  obtain ⟨a,_,hard⟩ := remaining A hA
  refine ⟨max a b,hb.trans (le_max_right ..),?_⟩
  intro ε pos
  obtain ⟨C,hC,count⟩ := (cheap.union hard) ε pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨good,eff,height,free⟩
  have shorter {m : ℝ} (le : m ≤ max a b) : shortFree F (m*B) := fun v hv ↦ free v
    ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans (mul_le_mul_of_nonneg_right le (by linarith))⟩
  obtain ⟨G,w,frame⟩ := frames F geo eff
  apply count F geo B big
  by_cases small : (∀ i,w i ≤ 1/2) ∨ ∃ p, G.degreeOf p=1 ∧ (∑ j ∈ Finset.univ.erase p,w j) ≤ 75/19
  · exact Or.inl ⟨eff,height,shorter (le_max_right ..),G,w,frame,small⟩
  obtain ⟨p,_,largest⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
  have ge (j : Fin 9) := largest j (Finset.mem_univ _)
  have heavy : 1/2 < w p := lt_of_not_ge (fun low ↦ small (Or.inl (fun j ↦ (ge j).trans low)))
  obtain ⟨L,onto,values,weights,cap,sides⟩ := frame
  have full := (surjectiveQuotient_effective L onto values).symm.trans eff
  exact Or.inr ⟨good,eff,height,shorter (le_max_left ..),G,w,p,⟨L,onto,values,weights,cap,sides⟩,ge,heavy,
    le_antisymm (heavyWeight_degreeOf_le_one weights heavy) (effective_degreeOf_pos full _),
    fun j hj ↦ lt_of_not_ge (fun low ↦ small (Or.inr ⟨j,hj,low⟩))⟩

end DimensionGrowth
