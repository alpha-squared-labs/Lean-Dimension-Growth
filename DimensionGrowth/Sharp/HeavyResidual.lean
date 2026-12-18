/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.RectangularCone
public import DimensionGrowth.Sharp.ThreeHeavy
public import DimensionGrowth.Sharp.FourLocalCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Tactic

/-! The two heavy models in nine coordinates. The regularity test
applies to the difference span of the current layer. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open SharpHeavy

def Claim.cubicHeavyResidual : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A M : ℝ), 1 ≤ A → 1 ≤ M →
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F → 2 ≤ B →
      fivefoldRankTwoResidual A F B → CardBound (zeroBox F (M*B)) (C*B^7)

theorem Result.cubicHeavyResidual : Claim.cubicHeavyResidual := by
  intro K _ _ A M ha hm
  obtain ⟨c,hc,three⟩ := Result.cubicThreeHeavy K A M ha hm
  obtain ⟨H,hH,height⟩ := fourHeavyBaseMap_height K A ha
  obtain ⟨b,hb,four⟩ := fourLayerCount rectangularCone_of_commonWidths K H hH
  obtain ⟨u,hu,layers⟩ := layerSum latticeMinima K ha hm hb
  obtain ⟨J,hj,cut⟩ := quotientIntersectionBox_degree boxesAndGrid_proved K 9 8 (by decide)
  have mp := zero_lt_one.trans_le hm
  refine ⟨J*M^7+(c+u),by positivity,?_⟩
  rintro F B geo hB ⟨rank,normal,low,G,w,L,frame⟩
  have ⟨sur,model,weights,_,box,_,_,_,_⟩ := frame
  have geoG := surjectiveQuotient_geoForm L sur geo model
  have rankG := (surjectiveQuotient_effective L sur model).symm.trans rank
  let σ := Tuple.sort w
  let R := M*B
  let Z := fourHeavyBaseMap L σ
  have bo : 1 ≤ B := by linarith
  have ru : 1 ≤ R := one_le_mul_of_one_le_of_one_le hm bo
  have expand : B ≤ R := le_mul_of_one_le_left (by linarith) hm
  obtain ⟨E,edeg,proper,test⟩ := fivefoldHeavy_fibreTest geoG rankG weights
  let S := {x ∈ zeroBox F R | eval (L x) E ≠ 0}
  have ex := cut 7 L F G E sur model geo edeg proper R ru
  norm_num only [Nat.cast_ofNat,show (9:ℝ)-2 = 7 by norm_num,Real.rpow_ofNat,R,mul_pow] at ex
  have main : CardBound S ((c+u)*B^7) := by
    by_cases mid : w (σ 3) ≤ 1/2
    · exact ((three F B G w L geo hB rank normal low frame mid).subset
        (S:=S) (fun x hx ↦ ⟨hx.1,(test _ hx.2).1⟩)).weaken
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hu.le) (by positivity))
    have heavy := lt_of_not_ge mid
    have cost := (sevenVariable_fourHeavyWeights geoG.1 rankG weights heavy).2.2
    have sum : (∑ i : Fin 3, w (σ (i.castAdd 4))) ≤ 1 := by
      rw [Fin.sum_univ_three]
      change w (σ 0)+w (σ 1)+w (σ 2) < 3/4 at cost
      change w (σ 0)+w (σ 1)+w (σ 2) ≤ 1
      linarith
    have low' := low.le.trans ((Real.rpow_le_rpow_of_exponent_le bo
      (by norm_num : (19/25:ℝ) ≤ 99/100)).trans (Real.rpow_le_rpow (by linarith) expand (by norm_num)))
    have hJ := height L σ w (coeffHeight F) _ sur (Height.one_le_mulHeight _) low' sum
      (by simpa only [mul_one] using box 1 le_rfl)
    have big (i : Fin 4) : 1/2 < w (σ (Fin.natAdd 3 i)) :=
      heavy.trans_le (Tuple.monotone_sort w
        (show (3:Fin 7) ≤ Fin.natAdd 3 i by change 3 ≤ 3+i.val; omega))
    have zeros (x) (hx : x ∈ S) : eval (L x) G = 0 := (model x).symm.trans hx.1.2
    have size : SharpNear.thin Z.ker 5 S := SharpHeavy.thin (m:=3) (h:=4) σ Z sur (fun _ _ ↦ rfl)
      geoG.1 weights big zeros (fun _ hx ↦ ⟨3,(test _ hx.2).1⟩)
    refine (layers (j:=5) (by decide) F G w L Z B S bo low.le frame (fun _ hx ↦ hx.1.1)
      size ?_).weaken (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) (by positivity))
    intro X sub width
    rw [show (7-((5:ℕ):ℝ)/100) = 139/20 by norm_num]
    apply (four G w L σ X R geoG.1 weights sur big (hB.trans expand)
      (fun _ hx ↦ (sub hx).1.1) width hJ).subset
    intro p hp
    have small : w (σ 2) ≤ 1/2 := by
        have pair := (sevenVariable_fourHeavyWeights geoG.1 rankG weights heavy).2.1
        change w (σ 0)+w (σ 2) < 1/2 at pair
        linarith [(weights.1 (σ 0)).1]
    have dim := fourHeavy_fibreDirections geoG.1 rankG weights small hp.2
    obtain ⟨nonzero,smooth⟩ := test (L p) (sub hp.1).2
    have full := sortedFibreIsKernel_of_rank (S:=L '' X) (y:=L p) (m:=3) (h:=4) geoG.1 weights
      (by rintro _ ⟨x,hx,rfl⟩; exact zeros x (sub hx)) ⟨p,hp.1,rfl⟩ σ big (Nat.succ_le_succ dim)
      ⟨3,nonzero⟩
    exact ⟨hp.1,full,smooth heavy _ full⟩
  rw [add_mul,mul_assoc J]
  apply (ex.union main).subset
  intro x hx
  exact (em _).imp (fun e ↦ ⟨hx,e⟩) (fun e ↦ ⟨hx,e⟩)

end DimensionGrowth
