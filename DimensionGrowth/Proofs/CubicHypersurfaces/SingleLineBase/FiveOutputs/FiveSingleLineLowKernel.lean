/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineHeightBudget
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineModelDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFrameHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightHessianHeight

/-! In the smaller-image branch of `Claim.fiveOutputsOneLine` the ground four-normal flag counts
the lower coefficient range. From twelve original variables onwards
this overlaps the strong coefficient cutoff. -/
public noncomputable section
open Module MvPolynomial Height
namespace DimensionGrowth.FiveSingleLine

/-- A simultaneous height bound for the ground free space, base plane,
vertex and hyperplane cut out by the gradient on the common radical axis. -/
theorem frameHeightBudget (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (G : Poly K 4) (L : Vec K n →ₗ[K] Vec K 5 × Vec K 4),
      let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
      let Q := (LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N
      F.IsHomogeneous 3 → G.IsHomogeneous 3 → Pi.single 0 1∉singularCone G → Function.Surjective L →
      (∀ x,eval x F=dot (L x).1 (ternarySquareCentreMap (Fin.tail (L x).2))+eval (L x).2 G) →
      let u := (dotProductEquiv K (Fin 4) (gradientAt G (Pi.single 0 1))).comp N
      u≠0 ∧
        planeHeight u.ker*planeHeight Q.ker^2*planeHeight N.ker*planeHeight (kernelSpace F)≤C*coeffHeight F^6 := by
  obtain ⟨a,ha,square⟩ := freeSpace_axisSquareHeight K n
  obtain ⟨b,hb,minor⟩ := frameMinorHeight K n
  refine ⟨a*b,one_le_mul_of_one_le_of_one_le ha hb,?_⟩
  intro F G L N Q hom cubic smooth sur form
  obtain ⟨nu,price⟩ := square F G L hom cubic smooth sur form
  exact ⟨nu,kernel_vertex_budget (zero_le_one.trans ha) (mulHeight_pos _) (mulHeight_pos _)
    (mulHeight_pos _) price (minor F G L hom cubic smooth sur form)⟩

theorem radical_lowCoefficient_shortFree (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10≤n) :
    ∃ M≥(1:ℝ),withEpsilon K n (fun F B ↦ singularCodim F 3 ∧ fiveSingleLineRadicalModel (geometric F) ∧
      (coeffHeight F≤B^(((n:ℝ)-8)/4) ∨ 12≤n) ∧ shortFree F (M*B)) := by
  obtain ⟨a,ha,price⟩ := frameHeightBudget K n
  obtain ⟨v,hv,long⟩ := shortFree_vertexHeight K n
  let c := max a v
  have ac : a≤c := le_max_left .. 
  have vc : v≤c := le_max_right ..
  have hc := ha.trans ac
  obtain ⟨M,one,count⟩ := fiveSingleLine_smallKernel_shortFree K n hn (c^2) (one_le_pow₀ hc)
  refine ⟨M,one,fun ε ep ↦ ?_⟩
  obtain ⟨A,pos,bound⟩ := ((strongCoefficientCutoff_proved K n).union count) ε ep
  refine ⟨A,pos,?_⟩
  rintro F geo B two ⟨cod,model,height,short⟩
  apply bound F geo B two
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  right
  have ground := radicalModel_descend F geo.1 cod model
  have eff := fiveSingleLineRadicalModel_effective ground
  obtain ⟨G,cubic,smooth,L,sur,form⟩ := ground
  let N := (LinearMap.snd K (Vec K 5) (Vec K 4)).comp L
  let Q := (LinearMap.funLeft K K (![1,2] : Fin 2 → Fin 4)).comp N
  let u := (dotProductEquiv K (Fin 4) (gradientAt G (Pi.single 0 1))).comp N
  obtain ⟨_,budget⟩ := price F G L geo.1 cubic smooth sur form
  have big : 1≤B := by linarith
  have low : coeffHeight F≤B^(((n:ℝ)-8)/4) := by
    rcases height with bound | dim
    · exact bound
    have dim' : (12:ℝ)≤n := by exact_mod_cast dim
    exact (le_of_not_ge high).trans (Real.rpow_le_rpow_of_exponent_le big (by linarith))
  have vert := long F M B one (zero_le_one.trans big) short
  rw [eff] at vert
  refine ⟨eff,⟨N.ker,_,Q.ker,frameFlag geo.1 cubic L sur form,?_⟩,short⟩
  apply kernel_height_of_lowCoefficient hn big hc (mulHeight_pos _) (mulHeight_pos _) (show 1≤planeHeight Q.ker from one_le_mulHeight _)
    (show 1≤planeHeight u.ker from one_le_mulHeight _) (show 0<planeHeight (kernelSpace F) from mulHeight_pos _) _ _ low
  · exact vert.trans (mul_le_mul_of_nonneg_right vc (mulHeight_pos _).le)
  · exact budget.trans (mul_le_mul_of_nonneg_right ac (pow_nonneg (mulHeight_pos _).le _))

end DimensionGrowth.FiveSingleLine
