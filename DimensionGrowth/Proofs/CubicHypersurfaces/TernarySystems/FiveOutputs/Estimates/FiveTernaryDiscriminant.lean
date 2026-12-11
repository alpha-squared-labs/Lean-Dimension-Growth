/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBasePointCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Algebra.MvPolynomial.Funext

/-! Every system of five independent ternary quadrics contains a
nonsingular member. Its discriminant is a nonzero polynomial in the
original five coefficients. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

private theorem nonsingularMember_coordinates (M : NormalForms k 3 5) :
    ∃ (S : Vec k 3 ≃ₗ[k] Vec k 3) (c : Vec k 5), ∀ x,
      dot c (M.mapValue x)=S x 0*S x 2+(S x 1)^2 := by
  let coord (i : Fin 5) := LinearMap.proj (R:=k) (φ:=fun _ : Fin 5 ↦ k) i
  have linearRead : ∃ (S : Vec k 3 ≃ₗ[k] Vec k 3) (l : Dual k (Vec k 5)),
      ∀ x,l (M.mapValue x)=S x 0*S x 2+(S x 1)^2 := by
    rcases M.base.eq_empty_or_nonempty with free|base
    · obtain ⟨L,c,onto,nc,ker,values⟩ := fiveTernary_projectionCentre M
      obtain ⟨κ,S,T,_,model⟩ := fiveTernary_coordinates_of_centreRank M
        (NeZero.ne _) L c onto ker values
        (baseFreeCentre_rank M free L c nc ker values)
      refine ⟨S,(coord 2+coord 1).comp T.toLinearMap,fun x ↦ ?_⟩
      change T (M.mapValue x) 2+T (M.mapValue x) 1=_
      rw [model];rfl
    obtain ⟨S,T,model⟩ := fiveTernary_basePoint_coordinates M base
    refine ⟨S,(coord 3+coord 2).comp T.toLinearMap,fun x ↦ ?_⟩
    change T (M.mapValue x) 3+T (M.mapValue x) 2=_
    rw [model];simp [ternarySquareCentreMap,mul_comm]
  obtain ⟨S,l,values⟩ := linearRead
  let E := dotProductEquiv k (Fin 5)
  refine ⟨S,E.symm l,fun x ↦ ?_⟩
  exact (DFunLike.congr_fun (E.apply_symm_apply l) (M.mapValue x)).trans (values x)

/-- In the actual five-dimensional linear family there is a nonsingular
ternary conic, regardless of the projection-centre rank. -/
theorem fiveTernary_nonsingularMember (M : NormalForms k 3 5) :
    ∃ c : Vec k 5,(quadricHessian k 3 (∑ i,c i • M.outputs i)).rank=3 := by
  obtain ⟨S,c,values⟩ := nonsingularMember_coordinates M
  let G : Poly k 3 := X 0*X 2+X 1^2
  have hom : G.IsHomogeneous 2 := ((isHomogeneous_X k 0).mul (isHomogeneous_X k 2)).add
    (by simpa using (isHomogeneous_X k (1:Fin 3)).pow 2)
  have mat : quadricHessian k 3 G=!![0,0,1;0,2,0;1,0,0] := by
    ext i j
    change eval 0 (pderiv j (pderiv i G))=_
    fin_cases i <;> fin_cases j <;> simp [G,pow_two,pderiv_X] <;> ring
  have full : effective G=3 := by
    rw [←quadricHessian_rank_effective hom]
    apply Matrix.rank_of_det_ne_zero
    rw [mat,det_fin_three]
    simpa using (NeZero.ne (2:k))
  let Q := ∑ i,c i • M.outputs i
  have homQ : Q.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul];exact (M.quadratic i).C_mul _
  have pull : linearPullback S.symm.toLinearMap Q=G := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback]
    simpa [Q,G,dot,NormalForms.mapValue,smul_eq_C_mul] using values (S.symm x)
  have low := effective_pullback_le_effective S.symm.toLinearMap Q
  rw [pull,full,←quadricHessian_rank_effective homQ] at low
  exact ⟨c,le_antisymm ((quadricHessian k 3 Q).rank_le_card_width.trans_eq
    (Fintype.card_fin _)) low⟩

omit [NeZero (2:k)] in
/-- A witnessed nonvanishing minor cuts out all lower-rank parameters
in this affine space by at least one equation. -/
theorem fiveTernary_rankDrop_dimension {d n m r : ℕ} (A : Matrix (Fin n) (Fin m) (Poly k (d+1)))
    (w : Vec k (d+1)) (high : r≤(A.map (eval w)).rank) :
    dimAtMost {x : Vec k (d+1) | (A.map (eval x)).rank<r} d := by
  obtain ⟨u,v,nz⟩ := (flagFrame_rank_iff_minor _ _).mp high
  let P := (A.submatrix u v).det
  have value (z : Vec k (d+1)) : eval z P=((A.map (eval z)).submatrix u v).det := by
    rw [show P=_ from rfl,RingHom.map_det]
    rfl
  apply dimAtMost_subset _ (hypersurface_dimAtMost (d:=d) (F:=P)
    (fun zero ↦ nz ((value w).symm.trans (by rw [zero,map_zero]))))
  intro z low
  change eval z P=0
  rw [value]
  by_contra nonzero
  exact (Nat.not_le_of_lt low) ((flagFrame_rank_iff_minor _ _).mpr ⟨u,v,nonzero⟩)

/-- Singular conics occupy at most four dimensions among the original
five combinations of normal quadrics. -/
theorem fiveTernary_lowMember_dimension (M : NormalForms k 3 5) :
    dimAtMost {c : Vec k 5 | (quadricHessian k 3 (∑ i,c i • M.outputs i)).rank<3} 4 := by
  let P : Mat (Poly k 5) 3 := Matrix.of fun j l ↦ ∑ i,X i*C (quadricHessian k 3 (M.outputs i) j l)
  have evalP (c : Vec k 5) : P.map (eval c)=quadricHessian k 3 (∑ i,c i • M.outputs i) := by
    ext j l
    simp [P,Matrix.map_apply,Matrix.sum_apply]
  obtain ⟨c,full⟩ := fiveTernary_nonsingularMember M
  have bound := fiveTernary_rankDrop_dimension (d:=4) P c (r:=3) (by rw [evalP,full])
  norm_num only [evalP] at bound
  exact bound

end DimensionGrowth
