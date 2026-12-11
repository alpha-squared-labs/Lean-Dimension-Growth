/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineDifferential
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank

/-! The rank-one Jacobian branch of `Claim.descendedSingularPlane`. Three independent quadratic
values in the seven coordinates lose at most one dimension after the
six-output quotient. The two remaining independent restrictions and the
three normal conditions are imposed on the same displacement. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private def baseLineSliceOutputs (x : Vec k 2) : Vec k 3 →ₗ[k] Vec k 7 where
  toFun a := ![a 0*x 0^2,a 0*(x 0*x 1),a 0*x 1^2,a 1*x 0,a 2*x 0,a 1*x 1,a 2*x 1]
  map_add' a b := by funext i;fin_cases i <;> simp [add_mul]
  map_smul' t a := by funext i;fin_cases i <;> simp [mul_assoc]

private theorem baseLineSliceOutputs_injective {x : Vec k 2} (nx : x≠0) : Function.Injective (baseLineSliceOutputs x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a eq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  have h : x i≠0 := hi
  fin_cases i
  · funext j;fin_cases j
    · exact (mul_eq_zero.mp (congrFun eq 0 : a 0*x 0^2=0)).resolve_right (pow_ne_zero 2 h)
    · exact (mul_eq_zero.mp (congrFun eq 3 : a 1*x 0=0)).resolve_right h
    · exact (mul_eq_zero.mp (congrFun eq 4 : a 2*x 0=0)).resolve_right h
  · funext j;fin_cases j
    · exact (mul_eq_zero.mp (congrFun eq 2 : a 0*x 1^2=0)).resolve_right (pow_ne_zero 2 h)
    · exact (mul_eq_zero.mp (congrFun eq 5 : a 1*x 1=0)).resolve_right h
    · exact (mul_eq_zero.mp (congrFun eq 6 : a 2*x 1=0)).resolve_right h

/-- At a low-rank normal parameter at least two independent quadratic
outputs survive on the actual kernel of its Jacobian. -/
theorem baseLineQuotient_lowJacobian_outputRank [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (p : Vec k 4)
    (low : (jacobian M.outputs p).rank≤1) :
    2≤finrank k (outputDirections M.mapValue (jacobian M.outputs p).mulVecLin.ker) := by
  let W := (jacobian M.outputs p).mulVecLin.ker
  let U := outputDirections M.mapValue W
  obtain ⟨x,nx,inside⟩ := baseLineQuotient_lowJacobian_slice M A one output p low
  let D := baseLineSliceOutputs x
  let t (z : Vec k 2) : Vec k 4 := ![x 0,x 1,z 0,z 1]
  let V (z : Vec k 2) := baseLineQuadraticValue (t z)
  have value (z : Vec k 2) : A (V z)∈U := by
    apply Submodule.subset_span
    exact ⟨t z,inside z,0,W.zero_mem,by rw [M.quadraticValue_origin,sub_zero,output]⟩
  have expansion (a : Vec k 3) : D a=a 0 • V 0+a 1 • (V ![1,0]-V 0)+a 2 • (V ![0,1]-V 0) := by
    funext j;fin_cases j <;> simp [D,t,V,baseLineSliceOutputs,baseLineQuadraticValue]
  have incl : D.range.map A≤U := by
    rintro v ⟨s,⟨a,rfl⟩,rfl⟩
    rw [expansion,map_add,map_add,map_smul,map_smul,map_smul,map_sub,map_sub]
    exact U.add_mem (U.add_mem (U.smul_mem _ (value 0)) (U.smul_mem _ (U.sub_mem (value _) (value 0))))
      (U.smul_mem _ (U.sub_mem (value _) (value 0)))
  have dim : finrank k D.range=3 := (LinearMap.finrank_range_of_inj (baseLineSliceOutputs_injective nx)).trans (by simp)
  have loss := Submodule.finrank_mono (show D.range ⊓ A.ker≤A.ker from inf_le_right)
  have nullity := subspace_map_nullity A D.range
  exact (show 2≤finrank k (D.range.map A) by omega).trans (Submodule.finrank_mono incl)

/-- For every fixed residual normal phase, constancy on the Jacobian
kernel imposes at least two affine-linear conditions on the six
coefficient displacements. The residual phase can depend on p. -/
theorem baseLineQuotient_rankOne_coefficientDimension [Infinite k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (p : Vec k 4)
    (low : (jacobian M.outputs p).rank≤1) (P : Vec k 4 → k) :
    dimAtMost (constantPhaseFrequencies P M.mapValue (jacobian M.outputs p).mulVecLin.ker) 4 := by
  let W := (jacobian M.outputs p).mulVecLin.ker
  let U := outputDirections M.mapValue W
  have two : 2≤finrank k U := baseLineQuotient_lowJacobian_outputRank M A one output p low
  rcases constantPhaseFrequencies_codim P M.mapValue W with empty | ⟨_,dim⟩
  · exact Or.inl empty
  · apply dimAtMost_of_affineDim_le
    have le : 6-finrank k U≤4 := by omega
    exact dim.trans (by exact_mod_cast le)

/-- On the joint four normal and six coefficient variables, a
constructible locus of rank-one displacements with constant residual
restriction has geometric codimension at least five. -/
theorem baseLineQuotient_rankOne_jointCodim [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (P : Vec k 4 → Vec k 4 → k)
    {Z : Set (Vec k (4+6))} {b : ℕ} (cz : complexity Z b)
    (low : ∀ z∈Z,(jacobian M.outputs (front (n:=6) z)).rank≤1)
    (restricted : ∀ z∈Z, back (m:=4) z∈constantPhaseFrequencies (P (front z)) M.mapValue (jacobian M.outputs (front (n:=6) z)).mulVecLin.ker) :
    codimAtLeast Z 5 := by
  let S := {p : Vec k 4 | (jacobian M.outputs p).rank≤1}
  have ds : dimAtMost S 1 := by
    rcases baseLineQuotient_lowJacobian_codim M A one output with empty | ⟨_,dim⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ dim
  have fib (p : Vec k 4) : dimAtMost {c : Vec k 6 | Fin.append p c∈Z} 4 := by
    by_cases on : p∈S
    · apply dimAtMost_subset _ (baseLineQuotient_rankOne_coefficientDimension M A one output p on (P p))
      intro c hc
      simpa only [show front (Fin.append p c)=p from funext (Fin.append_left p c),
        show back (Fin.append p c)=c from funext (Fin.append_right p c)] using restricted _ hc
    · apply Or.inl
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro c hc
      apply on
      change (jacobian M.outputs p).rank≤1
      simpa only [show front (Fin.append p c)=p from funext (Fin.append_left p c)] using low _ hc
  exact Or.inr ⟨by decide,affineDim_le_of_dimAtMost (incidence_dimension_over_head Z cz S ds low fib)⟩

end DimensionGrowth
