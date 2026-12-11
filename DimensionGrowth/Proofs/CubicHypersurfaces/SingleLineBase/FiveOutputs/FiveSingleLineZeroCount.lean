/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineZeroBudget
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineLowKernel
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff

/-! All coefficient heights in the short-free original box when the
restriction of the smaller-image model to its base plane is zero. -/
public noncomputable section
open Module Matrix MvPolynomial Height
namespace DimensionGrowth.FiveSingleLine

/-- For the zero binary restriction the four-normal height cubed times
the original vertex height costs at most nine powers of the cubic height. -/
theorem zeroRestriction_kernelHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G →
      Function.Surjective L →
      (∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G) →
      binaryRestriction G=0 → planeHeight N.ker^3*planeHeight (kernelSpace F)≤C*coeffHeight F^9 := by
  obtain ⟨a,ha,square⟩ := freeSpace_axisSquareHeight K n
  obtain ⟨b,hb,split⟩ := zeroRestriction_radicalHeight K n
  obtain ⟨c,hc,frame⟩ := frameHeightBudget K n
  refine ⟨a*b^2*c,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hb)) hc,?_⟩
  intro F G L N hom cubic smooth sur form zero
  let Q := (LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N
  have test (v) : v∈Q.ker ↔ (L v).2 1=0 ∧ (L v).2 2=0 :=
    ⟨fun h ↦ ⟨congrFun (show Q v=0 from h) 0,congrFun (show Q v=0 from h) 1⟩,
      fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2⟩
  obtain ⟨_,sq⟩ := square F G L hom cubic smooth sur form
  have second := split F G L hom cubic smooth sur form ((binaryRestriction_zero_iff F G L sur form test).mp zero)
  obtain ⟨_,budget⟩ := frame F G L hom cubic smooth sur form
  exact zeroRestriction_heightBudget (zero_le_one.trans ha) (mulHeight_pos _) (mulHeight_pos _).le
    (mulHeight_pos _) (mulHeight_pos _) (mulHeight_pos _) sq second budget

/-- Any condition on the residual for which the ninth-power height
bound holds gives the same original-box estimate. -/
theorem restriction_shortFree_of_kernelHeight (K : Type) [Field K] [NumberField K] (n : ℕ)
    (hn : 10≤n) (condition : Poly K 4 → Prop)
    (price : ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G → Function.Surjective L →
      (∀ v,eval v F=dot (L v).1 (ternarySquareCentreMap (Fin.tail (L v).2))+eval (L v).2 G) →
      condition G → planeHeight N.ker^3*planeHeight (kernelSpace F)≤C*coeffHeight F^9) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦
      (∃ G : Poly K 4,G.IsHomogeneous 3 ∧ Pi.single 0 1∉singularCone G ∧ condition G ∧ presents F
        (fun p : Vec K 5 × Vec K 4 ↦ dot p.1 (ternarySquareCentreMap (Fin.tail p.2))+eval p.2 G)) ∧
      shortFree F (M*B)) := by
  obtain ⟨a,ha,height⟩ := price
  obtain ⟨b,hb,vertex⟩ := shortFree_vertexHeight K n
  obtain ⟨M,one,count⟩ := fiveSingleLine_smallKernel_shortFree K n hn (a*b) (one_le_mul_of_one_le_of_one_le ha hb)
  refine ⟨M,one,fun ε ep ↦ ?_⟩
  obtain ⟨C,pos,bound⟩ := ((strongCoefficientCutoff_proved K n).union count) ε ep
  refine ⟨C,pos,?_⟩
  rintro F geo B two ⟨⟨G,cubic,smooth,member,L,sur,form⟩,short⟩
  apply bound F geo B two
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  have eff := fiveSingleLineRadicalModel_effective (F:=F) ⟨G,cubic,smooth,L,sur,form⟩
  have big : 1≤B := by linarith
  have long := vertex F M B one (zero_le_one.trans big) short
  rw [eff] at long
  exact Or.inr ⟨eff,⟨_,_,_,frameFlag geo.1 cubic L sur form,zeroRestriction_height_at_cutoff hn ha hb big
    (mulHeight_pos _).le (mulHeight_pos _).le (height F G L geo.1 cubic smooth sur form member) long (le_of_not_ge high)⟩,short⟩

theorem zeroRestriction_ground_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ zeroRestrictionModel F ∧ shortFree F (M*B)) :=
  restriction_shortFree_of_kernelHeight K n hn (fun G ↦ binaryRestriction G=0) (zeroRestriction_kernelHeight K n)

/-- The geometric zero restriction therefore has the uniform projective
count at every coefficient height in each short-free ambient dimension. -/
theorem zeroRestriction_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ singularCodim F 3 ∧
      zeroRestrictionModel (geometric F) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,count⟩ := zeroRestriction_ground_shortFree K n hn
  refine ⟨M,one,count.monoFamily ?_⟩
  rintro F _ geo ⟨cod,model,short⟩
  exact ⟨zeroRestrictionModel_descend F geo.1 cod model,short⟩

end DimensionGrowth.FiveSingleLine
