/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseRadicalTernarySection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import Mathlib.Algebra.MvPolynomial.Funext

/-! The rank-two members of the coefficient pencil at an active common
radical have codimension two. An isotropic radical cuts a zero
restriction. A nonisotropic radical cuts a base-free ternary pencil
whose translated members have rank at most one. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f : ℕ}

omit [IsAlgClosed k] in
private theorem lowHyperplaneRestriction (Q : Poly k 4) (hom : Q.IsHomogeneous 2)
    (J : Vec k 3 →ₗ[k] Vec k 4) (low : (quadricHessian k 4 Q).rank≤2)
    (inc : (quadricHessian k 4 Q).mulVecLin.ker≤J.range) :
    (quadricHessian k 3 (linearPullback J Q)).rank≤1 := by
  let A := quadricHessian k 4 Q
  let B := quadricHessian k 3 (linearPullback J Q)
  let U := A.mulVecLin.ker.comap J
  have cmp : U≤B.mulVecLin.ker := by
    intro y hy
    have zero : A *ᵥ J y=0 := hy
    apply dotProduct_eq_zero _
    intro x
    have a := quadric_normalIncrement (homogeneous_linearPullback J hom) x y
    have b := quadric_normalIncrement hom (J x) (J y)
    simp only [eval_linearPullback,map_add] at a
    rw [show quadricHessian k 4 Q *ᵥ J y=0 from zero,zero_dotProduct,add_zero] at b
    change (quadricHessian k 3 (linearPullback J Q) *ᵥ y) ⬝ᵥ x=0
    linear_combination b-a
  have dim := Submodule.finrank_map_le J U
  rw [show U.map J=A.mulVecLin.ker from Submodule.map_comap_eq_self inc] at dim
  have cap := dim.trans (Submodule.finrank_mono cmp)
  have ar := A.mulVecLin.finrank_range_add_finrank_ker
  have br := B.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at ar br
  change A.rank+finrank k A.mulVecLin.ker=4 at ar
  change B.rank+finrank k B.mulVecLin.ker=3 at br
  change finrank k A.mulVecLin.ker≤finrank k B.mulVecLin.ker at cap
  change A.rank≤2 at low
  change B.rank≤1
  omega

/-- Uniform coefficient codimension for an arbitrary translated
quadratic pencil whose fixed matrix moves the common radical vector. -/
theorem finiteBase_radical_coefficientRank (M : NormalForms k 4 f) (finite : M.base.Finite) (four : 4≤f)
    {p : Vec k 4} (np : p≠0) (rad : jacobian M.outputs p=0) (D : Poly k 4) (hd : D.IsHomogeneous 2)
    (active : quadricHessian k 4 D *ᵥ p≠0) :
    codimAtLeast {c : Vec k f | (quadricHessian k 4 ((∑ i,c i • M.outputs i)+D)).rank≤2} 2 := by
  let P (c : Vec k f) := (∑ i,c i • M.outputs i)+D
  let A (c) := quadricHessian k 4 (P c)
  let a := quadricHessian k 4 D *ᵥ p
  let l := dotProductEquiv k (Fin 4) a
  let W := l.ker
  have three : finrank k W=3 := by
    have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr active)
    rw [finrank_fin_fun] at dim
    change finrank k W+1=4 at dim
    omega
  have ph (c) : (P c).IsHomogeneous 2 :=
    (IsHomogeneous.sum _ _ _ (fun i _ ↦ by rw [smul_eq_C_mul];exact (M.quadratic i).C_mul _)).add hd
  have fixed (c) : A c *ᵥ p=a := by
    change quadricHessian k 4 ((∑ i,c i • M.outputs i)+D) *ᵥ p=_
    rw [map_add,add_mulVec,map_sum,Matrix.sum_mulVec]
    have each (i : Fin f) : quadricHessian k 4 (c i • M.outputs i) *ᵥ p=0 := by
      rw [map_smul,smul_mulVec,←M.jacobian_quadric_row,show (jacobian M.outputs p).row i=0 from congrFun rad i,smul_zero]
    simp only [each,Finset.sum_const_zero,zero_add]
    rfl
  have ev (c : Vec k f) (x) : eval x (P c)=dot c (M.mapValue x)+eval x D := by
    simp [P,dot,mapValue,smul_eq_C_mul]
  by_cases zero : p∈W
  · apply codim_subset (V:=constantPhaseFrequencies (fun x ↦ eval x D) M.mapValue W) ?_ (constantPhaseFrequencies_codim ..) ?_
    · intro c low
      have iso : p ⬝ᵥ (A c *ᵥ p)=0 := (dotProduct_comm ..).trans (by rw [fixed]; exact zero)
      have cut := lowHessian_crossHyperplane (A c) (quadricHessian_spec (ph c)).1 low p iso (fixed c ▸ active)
      rw [fixed] at cut
      have van (x : Vec k 4) (hx : x∈W) : eval x D+dot c (M.mapValue x)=0 := by
        have q := (quadricHessian_spec (ph c)).2.2 x
        have d : quad (A c) x=0 := cut x hx x hx
        rw [show quadricHessian k 4 (P c)=A c from rfl,d] at q
        have e := (mul_eq_zero.mp q.symm).resolve_left (NeZero.ne _)
        rwa [ev,add_comm] at e
      exact fun x hx y hy ↦ (van x hx).trans (van y hy).symm
    have dim := M.finiteBase_restrictionRank finite W
    rw [three] at dim
    omega
  let E := (finBasisOfFinrankEq k W three).equivFun.symm
  let J := W.subtype.comp E.toLinearMap
  have range : J.range=W := by rw [show J=W.subtype.comp E.toLinearMap from rfl,LinearMap.range_comp,E.range,Submodule.map_top,Submodule.range_subtype]
  have npair : l p≠0 := zero
  have span (x : Vec k 4) : ∃ y,∃ t : k,J y+t • p=x := by
    let t := l x/l p
    have mem : x-t • p∈W := by
      change l (x-t • p)=0
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ npair,sub_self]
    obtain ⟨y,hy⟩ := range.symm ▸ mem
    exact ⟨y,t,hy ▸ sub_add_cancel ..⟩
  obtain ⟨T,outputs,free⟩ := M.finiteBase_radical_ternarySection finite np rad J
    (W.subtype_injective.comp E.injective) (range.symm ▸ zero) span
  let D' := quadricHessian k 3 (linearPullback J D)
  have bound := T.quadraticPencil_rankCodim D' 0 1 (by omega)
    (fun g ↦ by simpa using T.baseFree_jacobianRank_dimension free g)
  apply codim_subset ?_ bound (by decide)
  intro c low
  have ker : (A c).mulVecLin.ker≤J.range := by
    rw [range]
    intro x hx
    change a ⬝ᵥ x=0
    rw [←fixed c,dotProduct_comm,(quadricHessian_spec (ph c)).1.dotProduct_mulVec_comm,
      show A c *ᵥ x=0 from hx,dotProduct_zero]
  have smaller := lowHyperplaneRestriction (P c) (ph c) J low ker
  have pull : linearPullback J (P c)=(∑ i,c i • T.outputs i)+linearPullback J D := by
    apply MvPolynomial.funext
    intro x
    simp [P,outputs,eval_linearPullback,smul_eq_C_mul]
  rw [pull,map_add] at smaller
  exact smaller

end DimensionGrowth.NormalForms
