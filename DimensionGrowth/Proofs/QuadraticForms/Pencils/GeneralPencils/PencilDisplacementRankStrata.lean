/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDisplacementHessianBlocks
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeEndpoints
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRows

/-! Displacement strata of regular binary pencils with arbitrary tangent dimension. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] {m n : ℕ}

/-- Low Hessian rank forces the displacement into the radical of one of the
finitely many singular members. Rank at most four forces the normal
displacement into the determinant divisor. -/
theorem displacementRankCodim (P : Pencil k m) (size : 5≤m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (sur : Function.Surjective R)
    (val : ∀ z,eval z F=quad (P.matrix (R z).2) (R z).1+
      dot (fun i ↦ eval (R z).2 (P.b i)) (R z).1+eval (R z).2 P.C)
    (minimum : P.minRank 3) (reg : P.regular) :
    codimAtLeast {h | (hessian F h).rank≤2} 5 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  let L := (splitEndpointCoordinates k m 2).symm.toLinearMap.comp R
  let X := (splitEndpointCoordinates k m 2).symm.toLinearMap.comp (LinearMap.inl k (Vec k m) (Vec k 2))
  have onto : Function.Surjective L := (splitEndpointCoordinates k m 2).symm.surjective.comp sur
  have blocks := P.displacementHessianBlocks hom R sur val minimum
  let D := (pencilPolynomial P).det
  have hD := SixRegular.memberDeterminant_homogeneous P
  have nz := SixRegular.memberDeterminant_nonzero P reg
  obtain ⟨S,_,lines⟩ := SixRegular.binary_rootLines (by omega : 0<m) hD nz
  let E := (Fintype.equivFin S).symm
  let W (i : Fin (Fintype.card S)) := (P.matrix (E i).val.rep).mulVecLin.ker.map X
  have dim (i) : dimAtMost (W i : Set (Vec k (m+2))) (↑(m-3 : ℕ)) := by
    let M := P.matrix (E i).val.rep
    have rank := minimum _ (E i).val.rep_ne_zero
    have sum := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at sum
    have small := Submodule.finrank_map_le X M.mulVecLin.ker
    change 3≤M.rank at rank
    have nullity : finrank k M.mulVecLin.ker≤m-3 := by omega
    exact Or.inr ⟨_,subspace_affineDim (W i),by exact_mod_cast small.trans nullity⟩
  let parts (i : Fin (Fintype.card S)) : Set (Vec k (m+2)) := W i
  have unionDim := dimAtMost_iUnion_fin (n:=m+2) (d:=↑(m-3 : ℕ)) parts dim
  let T : Set (Vec k (m+2)) := {0}∪⋃ i,parts i
  have origin : dimAtMost ({0} : Set (Vec k (m+2))) (↑(m-3 : ℕ)) := by
    rw [←Submodule.bot_coe (R:=k)]
    exact Or.inr ⟨_,subspace_affineDim _,by simp⟩
  have cod : codimAtLeast T 5 := Or.inr ⟨by omega,by
    rw [show m+2-5=m-3 by omega]
    exact affineDim_le_of_dimAtMost (dimAtMost_union origin unionDim)⟩
  constructor
  · apply MovingEightOpposite.restrict_cost (T:=L ⁻¹' T) _ (codimAtLeast_surjectivePreimage L onto cod)
    intro h hh
    obtain ⟨tang,q,nq,killed⟩ := (blocks h).2.1 hh
    have lift : L h=X (R h).1 := congrArg (splitEndpointCoordinates k m 2).symm (Prod.ext rfl tang)
    by_cases hd : (R h).1=0
    · exact Or.inl (show L h=0 by rw [lift,hd,map_zero])
    have singular : (P.matrix q).det=0 := by
      by_contra u
      exact hd (Matrix.mulVec_injective_of_det_ne_zero u (killed.trans (Matrix.mulVec_zero _).symm))
    obtain ⟨γ,hγ,inLine⟩ := (lines q).mp ((SixRegular.memberDeterminant_eval P q).trans singular)
    rw [γ.submodule_eq,Submodule.mem_span_singleton] at inLine
    obtain ⟨c,scalar⟩ := inLine
    have nc : c≠0 := fun zero ↦ nq (scalar ▸ (by rw [zero,zero_smul]))
    rw [←scalar,Pencil.matrix_smul,Matrix.smul_mulVec,smul_eq_zero,or_iff_right nc] at killed
    apply Or.inr
    apply Set.mem_iUnion.mpr
    refine ⟨E.symm ⟨γ,hγ⟩,?_⟩
    change L h∈(P.matrix (E (E.symm ⟨γ,hγ⟩)).val.rep).mulVecLin.ker.map X
    rw [E.apply_symm_apply]
    exact ⟨(R h).1,killed,lift.symm⟩
  · let N := (LinearMap.snd k (Vec k m) (Vec k 2)).comp R
    have ontoN : Function.Surjective N := Prod.snd_surjective.comp sur
    have thin : codimAtLeast {q : Vec k 2 | eval q D=0} 1 :=
      Or.inr ⟨by decide,affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=1) nz)⟩
    apply MovingEightOpposite.restrict_cost (T:=N ⁻¹' {q | eval q D=0}) _ (codimAtLeast_surjectivePreimage N ontoN thin)
    intro h hh
    change eval (R h).2 D=0
    rw [SixRegular.memberDeterminant_eval]
    by_contra unit
    have cap := (blocks h).1.trans hh
    rw [rank_of_det_ne_zero unit,Fintype.card_fin] at cap
    omega

/-- The parity-dependent opposite-scalar codimensions in the original
coordinates, with arbitrary vertex directions excluded by the frame kernel. -/
theorem oppositeRankStrata (P : Pencil k m) (size : 5≤m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (sur : Function.Surjective R)
    (model : ∀ z,eval z F=quad (P.matrix (R z).2) (R z).1+
      dot (fun i ↦ eval (R z).2 (P.b i)) (R z).1+eval (R z).2 P.C)
    (minimum : P.minRank 3) (reg : P.regular) (j : ℕ) :
    codimAtLeast {h | R h≠0 ∧ (hessian F h).rank=j} (if Even j then 9-2*j else 7-2*j) := by
  obtain ⟨two,four⟩ := P.displacementRankCodim size hom R sur model minimum reg
  by_cases tiny : j≤1
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro h ⟨nz,rk⟩
    exact nz ((P.displacementHessianBlocks hom R sur model minimum h).2.2 (rk.le.trans tiny) reg)
  by_cases low : j=2
  · subst j
    change codimAtLeast _ 5
    exact MovingEightOpposite.restrict_cost (fun h hx ↦ hx.2.le) two
  by_cases mid : j≤4
  · have cost : (if Even j then 9-2*j else 7-2*j)=1 := by
      have : j=3 ∨ j=4 := by omega
      rcases this with rfl|rfl <;> decide
    rw [cost]
    exact MovingEightOpposite.restrict_cost (fun h hx ↦ hx.2.le.trans mid) four
  have cost : (if Even j then 9-2*j else 7-2*j)=0 := by split <;> omega
  rw [cost]
  exact Or.inr ⟨Nat.zero_le _,(affineDim_mono (Set.subset_univ _)).trans_eq (by simp [affineDim_univ])⟩

end DimensionGrowth.Pencil
