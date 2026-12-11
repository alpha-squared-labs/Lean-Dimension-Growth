/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussHessianRank
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpans
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! The four-dimensional linear singular component of a cubic sevenfold.
Small Gauss dimension forces the Jacobian of its quaternary quadratic
outputs to have rank at most three everywhere. In particular its normal
map has no nonempty open on which all affine fibres are finite. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n t f : ℕ}

omit [IsAlgClosed k] [CharZero k] in
private theorem normalOutputs_finiteOpen (M : NormalForms k t f) (gen : M.genericallyFinite) :
    ∃ P : Poly k t, P≠0 ∧ ∀ y : Vec k f,{x | eval x P≠0 ∧ ∀ i,eval x (M.outputs i)=y i}.Finite := by
  obtain ⟨g,⟨x,nz⟩,finite⟩ := gen
  let P := aeval M.outputs g
  have val (z : Vec k t) : eval z P=eval (M.mapValue z) g := by
    change aeval (R:=k) z (aeval M.outputs g)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  refine ⟨P,fun eq ↦ nz (by rw [←val,eq,map_zero]),?_⟩
  intro y
  by_cases nonzero : eval y g≠0
  · exact (finite y nonzero).subset fun z hz ↦ (show M.mapValue z=y from funext hz.2)
  exact Set.finite_empty.subset (fun z hz ↦ (hz.1 (by rw [val,show M.mapValue z=y from funext hz.2,not_ne_iff.mp nonzero])).elim)

/-- Everywhere on a quaternary normal model of a small-Gauss cubic
sevenfold, the four normal directions give Jacobian rank at most three.
The exceptional parameters where all the output quadrics vanish are
included. -/
theorem sevenfold_quaternaryJacobian_bound {F : Poly k 9} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (gauss : dimAtMost (gaussCone F) 5) (M : NormalForms k 4 f) (model : M.hasModel F) (j : Fin f) :
    (∀ y : Vec k 4,(jacobian M.outputs y).rank≤3) ∧ ¬M.genericallyFinite := by
  have on := cubicGaussImage_hessianRank (a:=5) hom irr gauss
  have openBound (x : Vec k 4) (active : eval x (M.outputs j)≠0) : (jacobian M.outputs x).rank≤3 := by
    obtain ⟨p,zero,lower⟩ := normalModel_sectionHessian_of_jacobian hom M model id j x active
    have upper := on p zero
    change 2*(jacobian M.outputs x).rank≤_ at lower
    omega
  have all (y : Vec k 4) : (jacobian M.outputs y).rank≤3 := by
    by_contra! high
    obtain ⟨r,c,minor⟩ := (flagFrame_rank_iff_minor (jacobian M.outputs y) 4).mp high
    let D : Matrix (Fin f) (Fin 4) (Poly k 4) := fun i l ↦ pderiv l (M.outputs i)
    let P := (D.submatrix r c).det
    have ev (z : Vec k 4) : eval z P=((jacobian M.outputs z).submatrix r c).det := (eval z).map_det_submatrix ..
    have np : P≠0 := fun zero ↦ minor ((ev y).symm.trans (zero ▸ map_zero _))
    have value : ∃ x : Vec k 4, eval x (M.outputs j*P)≠0 := by
      by_contra! van
      exact mul_ne_zero (M.independent.ne_zero j) np (MvPolynomial.funext fun x ↦ (van x).trans (map_zero _).symm)
    obtain ⟨x,hit⟩ := value
    rw [map_mul] at hit
    have large := (flagFrame_rank_iff_minor (jacobian M.outputs x) 4).mpr ⟨r,c,ev x ▸ right_ne_zero_of_mul hit⟩
    have three := openBound x (left_ne_zero_of_mul hit)
    omega
  refine ⟨all,?_⟩
  intro gen
  obtain ⟨P,np,finite⟩ := normalOutputs_finiteOpen M gen
  obtain ⟨x,_,four⟩ := finiteOpenFibres_fullJacobian M.outputs P np finite _ (M.independent.ne_zero j)
  have three := all x
  omega

/-- A linear four-dimensional singular component in the original
sevenfold gives four or five independent quaternary outputs. Their
affine quadratic map has positive-dimensional general fibres. -/
theorem sevenfold_linearSpan_nonfinite {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    ∃ s, ∃ M : NormalForms (Alg K) 4 s, M.hasModel (geometric F) ∧ (s=4 ∨ s=5) ∧
      (∀ y,(jacobian M.outputs y).rank≤3) ∧ ¬M.genericallyFinite := by
  obtain ⟨Z,comp,cs⟩ := span
  let S := Submodule.span (Alg K) Z
  have linear : Z = (S : Set _) := by
    apply algebraicSet_eq_span_of_dim comp.1.1
    rw [comp.2.2.2,sing,show finrank (Alg K) (Submodule.span (Alg K) Z) = 5 by omega]
    norm_num
  have sub : (S : Set _)⊆singularCone (geometric F) := linear ▸ comp.2.2.1
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
  obtain ⟨s,M,model,dim⟩ := singularSpace_normalModel hom S (t:=4) (by omega) sub
  have ef : effective (geometric F)=effective F := effective_baseChange F
  rw [ef] at dim
  have cap : s+4≤9 := by
    obtain ⟨L,onto,_⟩ := model
    simpa [finrank_prod,finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective onto
  exact ⟨s,M,model,by omega,sevenfold_quaternaryJacobian_bound hom geo.2
    (dimAtMost_of_affineDim_le _ (d:=5) image) M model ⟨0,by omega⟩⟩

end DimensionGrowth
