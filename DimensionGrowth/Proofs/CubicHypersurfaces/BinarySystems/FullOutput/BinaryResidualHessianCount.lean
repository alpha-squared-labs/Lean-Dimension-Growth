/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryResidualRootCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SevenHessianWidthCount
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSingleIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSegreResidual
import Mathlib.Algebra.MvPolynomial.Funext

/-! A nonzero binary residual forces a seven-row Hessian minor on the
cubic itself. The width estimate therefore counts the original
short-vertex-free boxes without choosing an arithmetic Segre frame. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Under the rank-six bound on the cubic, the residual vanishes on
both coordinate axes of the Segre map. Its restriction to the marked
axis is the given nonzero cubic. -/
theorem nonzeroBinaryResidualSegre_sevenHessian {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (shape : nonzeroBinaryResidualSegre F) :
    ∃ x,eval x F=0 ∧ 7≤(hessian F x).rank := by
  obtain ⟨s,G,nz,cubic,L,onto,form⟩ := shape
  let P := segreBinaryProjection k s
  let M : NormalForms k 4 4 := {
    outputs := segrePolynomial k
    quadratic := fun i ↦ by fin_cases i <;> exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
    independent := by
      apply Fintype.linearIndependent_iff.mpr
      intro c rel i
      have atPoint (x : Vec k 4) : ∑ j,c j*segreFourValues x j=0 := by
        simpa only [smul_eq_C_mul,map_sum,map_mul,eval_C,segrePolynomial_eval,map_zero] using congrArg (eval x) rel
      fin_cases i
      · simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![1,0,1,0]
      · simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![1,0,0,1]
      · simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![0,1,1,0]
      · simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![0,1,0,1]
    residual := linearPullback P G
    cubic := homogeneous_linearPullback P cubic }
  have values (x : Vec k 4) : M.mapValue x=segreFourValues x := funext (segrePolynomial_eval x)
  have model : M.hasModel F := by
    refine ⟨L,onto,fun x ↦ ?_⟩
    change eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 (linearPullback P G)
    rw [values,eval_linearPullback]
    exact form x
  by_contra! small
  have both := normalModel_residualOnComplementaryBase hom (fun x hx ↦ by have := small x hx; omega)
    M model (by decide) (firstPair k) (fun x ↦ by simp [firstPair_apply])
    (fun x ↦ by rw [values,firstPair_apply]; simp [segreFourValues])
    (fun x ↦ by rw [values,lastPair_apply]; simp [segreFourValues])
  apply nz
  apply MvPolynomial.funext
  intro a
  let v : Vec k 4 := ![a 0,a 1,a 0,a 1]
  have first := (both v).1
  have last := (both v).2
  change eval _ (linearPullback P G)=0 at first last
  rw [eval_linearPullback,firstPair_apply] at first
  rw [eval_linearPullback,lastPair_apply] at last
  rw [map_zero]
  cases s
  · exact (congrArg (fun u ↦ eval u G) (show a=P ![v 0,v 1,0,0] by funext i; fin_cases i <;> rfl)).trans first
  · exact (congrArg (fun u ↦ eval u G) (show a=P ![0,0,v 2,v 3] by funext i; fin_cases i <;> rfl)).trans last

theorem binaryResidualSegre_elevenShortFree (K : Type) [Field K] [NumberField K] :
    ∃ A≥(1:ℝ),withEpsilon K 11 (fun F B ↦ effective F=8 ∧
      nonzeroBinaryResidualSegre (geometric F) ∧ shortFree F (A*B)) := by
  obtain ⟨A,one,count⟩ := sevenHessian_elevenShortFree K
  refine ⟨A,one,count.monoFamily ?_⟩
  rintro F _ geo ⟨eff,shape,free⟩
  obtain ⟨x,_,rank⟩ := nonzeroBinaryResidualSegre_sevenHessian (geo.1.map _) shape
  exact ⟨eff,⟨x,rank⟩,free⟩

theorem binaryResidualSegre_tenLowerShortFree (K : Type) [Field K] [NumberField K] :
    ∃ A≥(1:ℝ),withEpsilon K 10 (fun F B ↦ effective F=8 ∧
      nonzeroBinaryResidualSegre (geometric F) ∧ coeffHeight F≤B^(4/7:ℝ) ∧ shortFree F (A*B)) := by
  obtain ⟨A,one,count⟩ := eightEffective_sevenHessian_shortFree_atHeight K 10 (by decide) (by decide)
  refine ⟨A,one,count.monoFamily ?_⟩
  rintro F B geo ⟨eff,shape,height,free⟩
  obtain ⟨x,_,rank⟩ := nonzeroBinaryResidualSegre_sevenHessian (geo.1.map _) shape
  exact ⟨eff,⟨x,rank⟩,by convert height using 2; norm_num,free⟩

end DimensionGrowth
