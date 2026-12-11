/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteKernelHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineLightQuotient

/-! Four heavy directions in an eleven-coordinate arithmetic frame. The
next kernel has codimension five and costs at most H(F)^(11/6). -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- As soon as four heavy directions span a square-zero space, the
original cubic has either a small singular codimension-four kernel or
a small singular codimension-five kernel. All subspaces and both
Plücker height estimates are over the original number field. -/
theorem fiveSingleLineFinite_fourHeavySpaces (K : Type) [Field K] [NumberField K]
    (n : ℕ) (A : ℝ) (unit : 1≤A) : ∃ D≥(1:ℝ),∀ {F : Poly K n} {G : Poly K 9} {w : Vec ℝ 9},
    geoForm 3 F → effective F=9 → quotientFrame F A G w → 1<w (Tuple.sort w 0)+2*w (Tuple.sort w 5) →
    (∃ S : Submodule K (Vec K n),finrank K S+4=n ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤D*(coeffHeight F)^(4/3:ℝ)) ∨
    (∃ S : Submodule K (Vec K n),finrank K S+5=n ∧ (S:Set _)⊆singularCone F ∧
      planeHeight S≤D*(coeffHeight F)^(11/6:ℝ)) := by
  obtain ⟨D,du,k4⟩ := nineVariable_weightedKernelAt K n 4 (by decide) A (4/3) unit (by norm_num)
  obtain ⟨E,eu,k5⟩ := nineVariable_weightedKernelAt K n 5 (by decide) A (11/6) unit (by norm_num)
  refine ⟨max D E,du.trans (le_max_left ..),?_⟩
  intro F G w geo eff frame heavy
  let σ := Tuple.sort w
  let u := w ∘ σ
  obtain ⟨L,onto,values,weights,_,_⟩ := (show quotientFrame F A G w from frame)
  have g := surjectiveQuotient_geoForm L onto geo values
  have rank := (surjectiveQuotient_effective L onto values).symm.trans eff
  have mono : Monotone u := Tuple.monotone_sort w
  have binary : u 0+u 2+u 5≤1 := nineVariable_binaryPartialWeights g.1 rank weights
  have second : u 1≤1/3 := nineVariable_secondWeight g weights
  have carry : u 0+u 1+u 2+u 3≤4/3 := by linarith [mono (by decide : (3:Fin 9)≤5)]
  by_cases top : 1<u 0+2*u 4
  · obtain ⟨S,dim,sing,height⟩ := k4 geo frame top (by
      simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
      exact carry)
    exact Or.inl ⟨S,dim,sing,height.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Height.mulHeight_pos _).le _))⟩
  have nonnegative : 0≤u 0 := (weights.1 _).1
  have cheap : u 0+u 1+u 2+u 3+u 4≤11/6 := by linarith [le_of_not_gt top]
  obtain ⟨S,dim,sing,height⟩ := k5 geo frame heavy (by
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    exact cheap)
  exact Or.inr ⟨S,dim,sing,height.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Height.mulHeight_pos _).le _))⟩

end DimensionGrowth
