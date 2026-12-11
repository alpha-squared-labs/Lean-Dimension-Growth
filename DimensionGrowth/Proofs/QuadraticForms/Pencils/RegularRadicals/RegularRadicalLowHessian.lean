/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalPencilRankTests
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDisplacementRankStrata
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus

/-! Low Hessian displacements for the geometric binary pencil in
the count for pencils regular modulo the common radical. One nonzero maximal minor bounds every exceptional
direction. At the other directions its kernel is the common radical. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.RegularRadical
variable {k : Type} [Field k] {n N m : ℕ}

/-- One homogeneous maximal minor controls the exceptional directions,
including when the determinant of the whole pencil vanishes identically. -/
theorem regularDirectionMinor (P : Pencil k N) (p : Vec k 2) (rank : (P.matrix p).rank=m)
    (dim : m+finrank k P.commonRadical=N) :
    ∃ D : Poly k 2,D.IsHomogeneous m ∧ D≠0 ∧
      ∀ q : Vec k 2,eval q D≠0 → (P.matrix q).mulVecLin.ker=P.commonRadical := by
  obtain ⟨a,b,nonzero⟩ := (flagFrame_rank_iff_minor (P.matrix p) m).mp rank.ge
  let D := ((pencilPolynomial P).submatrix a b).det
  have values (t : Vec k 2) : eval t D=((P.matrix t).submatrix a b).det := by
    rw [show D=((pencilPolynomial P).submatrix a b).det from rfl,RingHom.map_det,←P.eval_matrix t]; rfl
  have hom : D.IsHomogeneous m := detHom _ (fun i j ↦ by
    change (X (0 : Fin 2)*C (P.M₀ (a i) (b j))+X 1*C (P.M₁ (a i) (b j))).IsHomogeneous 1
    rw [mul_comm (X 0),mul_comm (X 1)]
    exact ((isHomogeneous_X k _).C_mul _).add ((isHomogeneous_X k _).C_mul _))
  refine ⟨D,hom,fun zero ↦ nonzero (by rw [←values,zero,map_zero]),?_⟩
  intro q good
  have large := (flagFrame_rank_iff_minor (P.matrix q) m).mpr ⟨a,b,fun eq ↦ good ((values q).trans eq)⟩
  have dims := (P.matrix q).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le (show P.commonRadical≤(P.matrix q).mulVecLin.ker from iInf_le _ _)
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right large _).trans_eq (dims.trans dim.symm))

/-- The rank-at-most-two displacement locus has codimension at least
five in the original variables, with every vertex retained. -/
theorem lowHessianCodim [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k n} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (frame : P.hasModel F) (floor : P.minRank 3) (three : 3≤m)
    (dim : m+finrank k P.commonRadical=N) (peak : ∃ p : Vec k 2,(P.matrix p).rank=m) :
    codimAtLeast {h | (hessian F h).rank≤2} 5 := by
  obtain ⟨R,sur,val⟩ := frame
  let L := (splitEndpointCoordinates k N 2).symm.toLinearMap.comp R
  let X := (splitEndpointCoordinates k N 2).symm.toLinearMap.comp (LinearMap.inl k (Vec k N) (Vec k 2))
  have onto : Function.Surjective L := (splitEndpointCoordinates k N 2).symm.surjective.comp sur
  obtain ⟨p,atP⟩ := peak
  obtain ⟨D,homD,nz,regular⟩ := regularDirectionMinor P p atP dim
  obtain ⟨S,_,lines⟩ := SixRegular.binary_rootLines (by omega : 0<m) homD nz
  let E := (Fintype.equivFin S).symm
  let W (i : Fin (Fintype.card S)) := (P.matrix (E i).val.rep).mulVecLin.ker.map X
  have bound (U : Submodule k (Vec k N)) (cap : finrank k U≤N-3) :
      dimAtMost (U.map X : Set (Vec k (N+2))) (↑(N-3 : ℕ)) :=
    Or.inr ⟨_,subspace_affineDim _,by exact_mod_cast (Submodule.finrank_map_le X U).trans cap⟩
  have roots (i : Fin (Fintype.card S)) : dimAtMost (W i : Set (Vec k (N+2))) (↑(N-3 : ℕ)) := by
    let M := P.matrix (E i).val.rep
    have rank := floor _ (E i).val.rep_ne_zero
    have sum := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at sum
    change 3≤M.rank at rank
    have arithmetic (a b l : ℕ) (h : 3≤a) (eq : a+b=l) : b≤l-3 := by omega
    exact bound M.mulVecLin.ker (arithmetic _ _ _ rank sum)
  let parts (i : Fin (Fintype.card S)) : Set (Vec k (N+2)) := W i
  let T := (P.commonRadical.map X : Set (Vec k (N+2)))∪⋃ i,parts i
  have cod : codimAtLeast T 5 := Or.inr ⟨by omega,by
    rw [show N+2-5=N-3 by omega]
    exact affineDim_le_of_dimAtMost (dimAtMost_union (bound _ (by omega)) (dimAtMost_iUnion_fin parts roots))⟩
  apply MovingEightOpposite.restrict_cost (T:=L ⁻¹' T) _ (codimAtLeast_surjectivePreimage L onto cod)
  intro h hh
  obtain ⟨tang,q,nq,killed⟩ := (P.displacementHessianBlocks hom R sur val floor h).2.1 hh
  have lift : L h=X (R h).1 := congrArg (splitEndpointCoordinates k N 2).symm (Prod.ext rfl tang)
  by_cases eq : eval q D=0
  · obtain ⟨γ,hγ,inLine⟩ := (lines q).mp eq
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
  · exact Or.inl ⟨(R h).1,regular q eq ▸ (show (R h).1∈(P.matrix q).mulVecLin.ker from killed),lift.symm⟩

end DimensionGrowth.RegularRadical
