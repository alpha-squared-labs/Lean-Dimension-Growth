/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.VeroneseSquareSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryEndpointStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import Mathlib.Algebra.MvPolynomial.Funext

/-! The smaller-image alternative for six independent quaternary
quadrics in the endpoint incidence estimates for quadratic outputs. The dense ternary section identifies the
image relations. The complete square presentation and its unique
common radical are obtained over the original characteristic-zero field. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

/-- If all four-column Jacobian minors vanish, the output is exactly
the complete ternary square, pulled back by a split surjective linear
map. The output change, the quotient, and a section are over the given
field. -/
theorem sixQuaternary_smallRank_square (M : NormalForms k 4 6)
    (rank : ∀ x,(jacobian M.outputs x).rank≤3) :
    ∃ (L : Vec k 4 →ₗ[k] Vec k 3) (E : Vec k 3 →ₗ[k] Vec k 4) (T : Vec k 6 ≃ₗ[k] Vec k 6),
      (∀ t,L (E t)=t) ∧ ∀ x,T (M.mapValue x)=sixTernarySquare (L x) := by
  obtain ⟨E,_,ind,transfer⟩ := quaternaryNormal_dominantPlane M (by decide) rank
  let Q (i) := linearPullback E (M.outputs i)
  let N : NormalForms k 3 6 := ⟨Q,fun i ↦ homogeneous_linearPullback E (M.quadratic i),
    ind,0,isHomogeneous_zero _ _ _⟩
  obtain ⟨T,coords⟩ := sixTernary_outputCoordinates N
  let a (i j : Fin 3) := T.toLinearMap.toMatrix' (sixTernaryEntryIndex i j)
  let J (i j : Fin 3) := linForm (a i j)
  let A (i j : Fin 3) := aeval (R:=k) M.outputs (J i j)
  have entry {r : ℕ} (P : Fin 6 → Poly k r) (x : Vec k r) (i j : Fin 3) :
      eval x (aeval P (J i j))=sixTernarySymmetric (T (fun h ↦ eval x (P h))) i j := by
    calc
      _ = a i j ⬝ᵥ (fun h ↦ eval x (P h)) := by simp [J,linForm,dotProduct]
      _ = _ := congrFun (T.toLinearMap.toMatrix'_mulVec (fun h ↦ eval x (P h))) (sixTernaryEntryIndex i j)
  have restrict (x : Vec k 3) : N.mapValue x=M.mapValue (E x) := funext fun i ↦ eval_linearPullback E x (M.outputs i)
  have eqN (x : Vec k 3) (i j : Fin 3) : sixTernarySymmetric (T (N.mapValue x)) i j=x i*x j := by
    rw [coords,sixTernarySymmetric_square]
    rfl
  have sectionN (i j) : aeval (R:=k) Q (J i j)=X i*X j := MvPolynomial.funext fun x ↦ by
    rw [entry,map_mul,eval_X,eval_X]; exact eqN x i j
  have sectionA (i j) : linearPullback E (A i j)=X i*X j := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback,map_mul,eval_X,eval_X]
    have h := eqN x i j
    rw [restrict] at h
    exact (entry M.outputs (E x) i j).trans h
  have hA (i) : (A i i).IsHomogeneous 2 := by
    change (aeval M.outputs (linForm (a i i))).IsHomogeneous 2
    simp only [linForm,map_sum,map_mul,aeval_C,aeval_X]
    exact (homogeneousSubmodule (Fin 4) k 2).sum_mem fun h _ ↦ (M.quadratic h).C_mul _
  have sq (i j) : (A i j)^2=A i i*A j j := by
    have eq := (transfer ((J i j)^2-J i i*J j j)).mp (by
      change aeval (R:=k) Q _=0
      rw [map_sub,map_pow,map_mul,sectionN,sectionN,sectionN]
      ring)
    simpa only [A,map_sub,map_pow,map_mul,sub_eq_zero] using eq
  obtain ⟨L,left,prod⟩ := veroneseSection_linearProducts E A hA sectionA sq
  refine ⟨L,E,T,left,fun x ↦ sixTernarySymmetric_injective ?_⟩
  rw [sixTernarySymmetric_square]
  apply Matrix.ext
  intro i j
  exact (entry M.outputs x i j).symm.trans (prod x i j)

end DimensionGrowth
