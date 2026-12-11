/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineElevenPolarRemaining
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineLowPencilCount

/-! Entire removal of the two-direction range from the eleven-coordinate
rank-one-marked five-output middle estimate. -/
public noncomputable section
open Module
namespace DimensionGrowth

@[expose] def fiveSingleLineElevenNoPencil (K : Type) [Field K] [NumberField K] (A D E M : ℝ) : Family K 11 :=
  fun F B ↦ fiveSingleLineElevenPolarRemaining K A D E M F B ∧ ∀ (G : Poly K 9) (w : Vec ℝ 9),
    quotientFrame F A G w → w (Tuple.sort w 0)+2*w (Tuple.sort w 6)≤1 → w (Tuple.sort w 0)+2*w (Tuple.sort w 7)≤1

/-- All two-direction arithmetic frames now have the original-field
projective count, including the pencils consisting entirely of rank-two
members. The only possibilities are the infinite low-rank nets and the
at-most-one-direction frames. -/
theorem fiveSingleLineFinite_eleven_iff_noPencil (seven : Claim.cubicSevenfolds) (K : Type) [Field K] [NumberField K] :
    fiveSingleLineMiddleCount K 11 (singleLineRankOneModel 5) 4 ↔
      ∀ A≥(1:ℝ),∀ D≥(1:ℝ),∀ E≥(1:ℝ),∃ M≥(1:ℝ),withEpsilon K 11 (fiveSingleLineElevenNoPencil K A D E M) := by
  rw [fiveSingleLineFinite_eleven_iff_polarRemaining seven K]
  constructor
  · intro all A ha D hd E he
    obtain ⟨M,mu,count⟩ := all A ha D hd E he
    exact ⟨M,mu,count.monoFamily fun _ _ _ h ↦ h.1⟩
  intro all A ha D hd E he
  obtain ⟨N,nu,pencils⟩ := fourSpaceLowPencil_projective K 11 (by decide) E he
  obtain ⟨R,ru,rest⟩ := all A ha D hd E he
  let M := max N R
  refine ⟨M,nu.trans (le_max_left ..),fun ε ep ↦ ?_⟩
  obtain ⟨C,cp,count⟩ := (pencils.union rest) ε ep
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨⟨cod,model,lower,upper,free,four,five,frame⟩,allFrames⟩
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have shrink {r : ℝ} (small : r≤M) : shortFree F (r*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right small bp.le)⟩
  apply count F geo B two
  by_cases ordinary : ∀ (G : Poly K 9) (w : Vec ℝ 9),quotientFrame F A G w →
      w (Tuple.sort w 0)+2*w (Tuple.sort w 6)≤1 → w (Tuple.sort w 0)+2*w (Tuple.sort w 7)≤1
  · exact Or.inr ⟨⟨⟨cod,model,lower,upper,shrink (le_max_right ..),four,five,frame⟩,allFrames⟩,ordinary⟩
  push Not at ordinary
  obtain ⟨G,w,fr,six,heavy⟩ := ordinary
  have fiveLight : w (Tuple.sort w 0)+2*w (Tuple.sort w 5)≤1 := by
    have order : w (Tuple.sort w 5)≤w (Tuple.sort w 6) := Tuple.monotone_sort w (by decide : (5:Fin 9)≤6)
    linarith only [order,six]
  obtain ⟨S,dim,sing,rk,price,low⟩ := (allFrames G w fr fiveLight).2.2 six heavy
  obtain ⟨Q,forms,_,finite,_,_⟩ := (show singleLineRankOneModel 5 F from model)
  have eff := genericallyFiniteNormal_effective geo.1 Q forms finite
  have coeff := upper.le.trans ((Real.rpow_le_rpow_of_exponent_le one (by norm_num : (19/25:ℝ)≤1)).trans_eq (Real.rpow_one B))
  exact Or.inl ⟨cod,by omega,coeff,shrink (le_max_left ..),S,dim,price,sing,rk,low⟩

end DimensionGrowth
