/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.TernaryReducedTransversePlane
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundVertexBoundary
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.ShiftedSmoothCubicSums
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.Combinatorics.Nullstellensatz

/-! Coordinates for the binary smooth section in the three spatial
normal coordinates. The marked coordinate is retained among the two
frozen coordinates on every affine fibre. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]

private def pencilNormalFrame (w : Vec k 2) (t : k) : Vec k 4 ≃ₗ[k] Vec k 2 × Vec k 2 where
  toFun a := (![a 3,a 1-w 0*a 3],![a 0,a 2-w 1*a 3-t*(a 1-w 0*a 3)])
  invFun p := ![p.2 0,w 0*p.1 0+p.1 1,w 1*p.1 0+t*p.1 1+p.2 1,p.1 0]
  left_inv a := by funext i;fin_cases i <;> simp
  right_inv p := by ext i <;> fin_cases i <;> simp; ring
  map_add' a b := by ext i <;> fin_cases i <;> simp <;> ring
  map_smul' c a := by ext i <;> fin_cases i <;> simp <;> ring

theorem reduced_normal_frame (large : 3<ringChar k) (size : 6<Fintype.card k)
    (C : Poly k 4) (hom : C.IsHomogeneous 3)
    (sq : Squarefree (geometric (linearPullback (flagTailLift (k:=k) (b:=3)) C))) :
    ∃ (E : Vec k 4 ≃ₗ[k] Vec k 2 × Vec k 2) (D : Poly k (2+2)),D.IsHomogeneous 3 ∧
      (∀ t,(E t).2 0=t 0) ∧ (∀ x z,eval (Fin.append x z) D=eval (E.symm (x,z)) C) ∧
      freezeTrailing (0:Vec k 2) D≠0 ∧ singularCone (geometric (freezeTrailing (0:Vec k 2) D))⊆{0} := by
  let P := linearPullback (flagTailLift (k:=k) (b:=3)) C
  have ph : P.IsHomogeneous 3 := homogeneous_linearPullback _ hom
  obtain ⟨w,t,nz,smooth⟩ := ternaryReduced_transversePlane ph sq large size
  let E := pencilNormalFrame w t
  let T := (splitEndpointCoordinates k 2 2).trans E.symm
  let D := linearPullback T.toLinearMap C
  let Q := linearPullback (cubicPencilMap w t) P
  have dh : D.IsHomogeneous 3 := homogeneous_linearPullback _ hom
  have form (x z) : eval (Fin.append x z) D=eval (E.symm (x,z)) C := by
    rw [show D=_ from rfl,eval_linearPullback]
    change eval (E.symm (front (Fin.append x z),back (Fin.append x z))) C=_
    rw [show (front (Fin.append x z),back (Fin.append x z))=(x,z) from (splitEndpointCoordinates k 2 2).apply_symm_apply (x,z)]
  have restr : freezeTrailing (0:Vec k 2) D=Q := by
    apply sub_eq_zero.mp
    apply eq_zero_of_eval_zero_at_prod_finset _ fun _ ↦ Finset.univ
    · intro i
      have ds := (cubicSlice_leading D dh (0:Vec k 2)).1
      have qs : Q.totalDegree≤3 := (homogeneous_linearPullback _ ph).totalDegree_le
      exact ((degreeOf_le_totalDegree _ _).trans ((totalDegree_sub _ _).trans (max_le ds qs))).trans_lt (by simpa using (show 3<Fintype.card k by omega))
    intro x _
    rw [map_sub,sub_eq_zero,eval_freezeTrailing,form,show Q=_ from rfl,eval_linearPullback,show P=_ from rfl,eval_linearPullback]
    apply congrArg (fun z ↦ eval z C)
    funext i
    fin_cases i <;> simp [E,pencilNormalFrame,flagTailLift,cubicPencilMap] <;> rfl
  exact ⟨E,D,dh,fun _ ↦ rfl,form,restr ▸ nz,restr ▸ smooth⟩

end DimensionGrowth.QuadricFourNormal
