/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicCoordinates

/-! The square coordinates of a compatible centre take at most four
pairs of values, in every ground frame for the active conic. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open RegularRadical

theorem quadricConic_binaryLevels {k : Type} [Field k] [Fintype k] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (V : QuadricConicFrame M B)
    (σ : k) (ns : σ≠0) (v : Vec k N) :
    ∃ Y : Finset (Vec k 2),Y.card≤4 ∧ ∀ t : Vec k 3,v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range →
      Fin.tail (V.coordinates t)∈Y := by
  let Y := univ.filter fun x : Vec k 2 ↦ ∀ i,V.frequency v i+σ*veronese x i=0
  refine ⟨Y,?_,?_⟩
  · rcases Y.eq_empty_or_nonempty with empty|⟨t,ht⟩
    · simp [empty]
    let grid := ({![t 0,t 1],![t 0,-t 1],![-t 0,t 1],![-t 0,-t 1]} : Finset (Vec k 2))
    have cap : grid.card≤4 := (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_le_two ..) 1)) 1)
    apply (card_le_card (t:=grid) ?_).trans cap
    intro x hx
    have eq (i : Fin 3) : veronese x i=veronese t i := mul_left_cancel₀ ns
      (add_left_cancel (((mem_filter.mp hx).2 i).trans ((mem_filter.mp ht).2 i).symm))
    have sq₀ : x 0^2=t 0^2 := eq 0
    have sq₁ : x 1^2=t 1^2 := eq 2
    have rep : x=![x 0,x 1] := by ext i;fin_cases i <;> rfl
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq₀ with h|h <;> rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq₁ with j|j <;>
      rw [rep,h,j] <;> simp [grid]
  intro t ht
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun i ↦ ?_⟩
  obtain ⟨x,hx⟩ := ht
  have orth : (V.axes i).val ⬝ᵥ (v+σ • quadricZeroCentreOutputs B t)=0 := by
    rw [←hx,show M.mulVecLin x=M*ᵥx from rfl,sym.dotProduct_mulVec_comm,show M*ᵥ(V.axes i).val=0 from (V.axes i).property,dotProduct_zero]
  simpa only [dotProduct_add,dotProduct_smul,smul_eq_mul,←quadricRadicalOutput_eval,V.output,QuadricConicFrame.frequency] using orth

end DimensionGrowth
