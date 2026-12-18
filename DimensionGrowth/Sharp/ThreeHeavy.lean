/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LayerSum
public import DimensionGrowth.Sharp.ThreeLocalPlanes
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilOriginalBoxCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import Mathlib.Tactic

/-! Three heavy coordinates. The pencil exceptions are removed once
and the polar rank test is repeated on each layer. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open SharpHeavy

def Claim.cubicThreeHeavy : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A M : ℝ), 1 ≤ A → 1 ≤ M →
    ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ) (G : Poly K 7) (w : Vec ℝ 7)
      (L : Vec K 9 →ₗ[K] Vec K 7), geoForm 3 F → 2 ≤ B → effective F = 7 →
      ¬singularCodim F 1 → coeffHeight F < B^(19/25:ℝ) → fivefoldHeavyFrame A F B G w L →
      w (Tuple.sort w 3) ≤ 1/2 →
      CardBound {x ∈ zeroBox F (M*B) | eval (L x) (pderiv (Tuple.sort w 6) G) ≠ 0} (C*B^7)

theorem Result.cubicThreeHeavy : Claim.cubicThreeHeavy := by
  intro K _ _ A M ha hm
  obtain ⟨C,hc,planes⟩ := localPlanes A ha (fourCoordinateDivisorEstimate_proof K) M hm
  obtain ⟨d,hd,sum⟩ := threeLayerCount latticeMinima K
  obtain ⟨b,hb,cut⟩ := quotientIntersectionBox boxesAndGrid_proved K 9
  obtain ⟨u,hu,layers⟩ := layerSum latticeMinima K ha hm (mul_pos hd hc)
  have mp := zero_lt_one.trans_le hm
  refine ⟨b*M^7+u,by positivity,?_⟩
  intro F B G w L geo hB rank normal low frame mid
  let σ := Tuple.sort w
  let R := M*B
  let Z := threeHeavyBaseMap L σ
  have bo : 1 ≤ B := by linarith
  have ru : 1 ≤ R := one_le_mul_of_one_le_of_one_le hm bo
  obtain ⟨e,per⟩ := planes F B G w L geo hB rank normal low frame mid
  have ⟨sur,model,weights,_,_,_,_,_,cases⟩ := frame
  have geoG := surjectiveQuotient_geoForm L sur geo model
  have rankG := (surjectiveQuotient_effective L sur model).symm.trans rank
  obtain ⟨heavy,_,binary⟩ := cases.resolve_right (fun four ↦ (not_lt_of_ge mid) four.1)
  obtain ⟨E,degree,proper,chart⟩ := threeHeavy_chartTest geoG σ e
  have ex := cut 7 L F G E sur model geo degree proper R ru
  let S := {x ∈ zeroBox F R | eval (L x) (pderiv (σ 6) G) ≠ 0 ∧ eval (L x) E ≠ 0}
  have big (i : Fin 3) : 1/2 < w (σ (Fin.natAdd 4 i)) :=
    heavy.trans_le (Tuple.monotone_sort w
      (show (4:Fin 7) ≤ Fin.natAdd 4 i by change 4 ≤ 4+i.val; omega))
  have zeros (x) (hx : x ∈ S) : eval (L x) G = 0 := (model x).symm.trans hx.1.2
  have size : SharpNear.thin Z.ker 4 S := SharpHeavy.thin (m:=4) (h:=3) σ Z sur (fun _ _ ↦ rfl)
    geoG.1 weights big zeros (fun _ hx ↦ ⟨2,hx.2.1⟩)
  have main : CardBound S (u*B^7) := by
    refine layers (j:=4) (by decide) F G w L Z B S bo low.le
      frame (fun _ hx ↦ hx.1.1) size ?_
    intro X sub width
    have slope : slopeBound Z X R C e := fun t ht ↦
      (per t ht).subset fun _ hy ↦ ⟨Set.image_mono (show X ⊆ zeroBox F R from fun _ hx ↦ (sub hx).1) hy.1,hy.2⟩
    rw [show (7-((4:ℕ):ℝ)/100) = 174/25 by norm_num]
    refine sum G L σ X (collisions L w X) R C e rankG binary ru hc width (fun _ hx ↦ hx.1) slope ?_
    intro p hp
    obtain ⟨finite,away⟩ := chart (L p) (sub hp.1).2.2
    have dim := threeHeavy_fibreDirections geoG.1 rankG weights heavy mid hp.2
    refine ⟨finite,away,(by decide : 1 ≤ 2).trans dim,?_⟩
    exact sortedFibreIsKernel_of_rank (S:=L '' X) (y:=L p) (m:=4) (h:=3) geoG.1 weights
      (by rintro _ ⟨x,hx,rfl⟩; exact zeros x (sub hx)) ⟨p,hp.1,rfl⟩ σ big (Nat.succ_le_succ dim)
      ⟨2,(sub hp.1).2.1⟩
  norm_num only [Nat.cast_ofNat,show (9:ℝ)-2 = 7 by norm_num,Real.rpow_ofNat,R,mul_pow] at ex
  rw [add_mul,mul_assoc b]
  apply (ex.union main).subset
  rintro x ⟨hx,nonzero⟩
  by_cases eq : eval (L x) E = 0
  · exact Or.inl ⟨hx,eq⟩
  · exact Or.inr ⟨hx,nonzero,eq⟩

end DimensionGrowth
