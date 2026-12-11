/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImagePolarRestriction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageCoefficientPencil
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import Mathlib.Algebra.MvPolynomial.Funext

/-! Projection along a common radical of a finite-base quaternary net.
On each complementary three-space the original independent outputs form
a base-free ternary system. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f : ℕ}

omit [IsAlgClosed k] in
theorem radical_translate (M : NormalForms k 4 f) {p : Vec k 4} (rad : jacobian M.outputs p=0)
    (x : Vec k 4) (a : k) : M.mapValue (x+a • p)=M.mapValue x := by
  funext i
  have az : quadricHessian k 4 (M.outputs i) *ᵥ p=0 := (M.jacobian_quadric_row p i).symm.trans (congrFun rad i)
  have van := (quadricHessian_spec (M.quadratic i)).2.2 p
  change p ⬝ᵥ (quadricHessian k 4 (M.outputs i) *ᵥ p)=_ at van
  rw [az,dotProduct_zero] at van
  have emp : eval p (M.outputs i)=0 := (mul_eq_zero.mp van.symm).resolve_left (NeZero.ne _)
  change eval (x+a • p) (M.outputs i)=eval x (M.outputs i)
  rw [quadric_normalIncrement (M.quadratic i),mulVec_smul,az,smul_zero,zero_dotProduct,
    (M.quadratic i).eval_smul,emp,mul_zero,add_zero,add_zero]

/-- Every affine base point is on the radical axis. -/
theorem finiteBase_radical_zeroFibre (M : NormalForms k 4 f) (finite : M.base.Finite) {p : Vec k 4}
    (np : p≠0) (rad : jacobian M.outputs p=0) {x : Vec k 4} (zero : M.mapValue x=0) : x∈k ∙ p := by
  by_contra outside
  let S := (k ∙ p)⊔k ∙ x
  have size : finrank k S=2 := by
    rw [show S=(k ∙ p)⊔k ∙ x from rfl,Submodule.finrank_sup_span_singleton outside,finrank_span_singleton np]
  have subset : (S:Set _)⊆M.fiber 0 := by
    intro z hz
    obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
    change M.mapValue (a • p+b • x)=0
    rw [add_comm,M.radical_translate rad,M.quadraticValue_scale,zero,smul_zero]
  have bound := (affineDim_mono subset).trans (affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M finite 0))
  rw [subspace_affineDim,size] at bound
  norm_num at bound

/-- The same ordered output tuple on any complement remains independent
and has no projective base point. -/
theorem finiteBase_radical_ternarySection (M : NormalForms k 4 f) (finite : M.base.Finite) {p : Vec k 4}
    (np : p≠0) (rad : jacobian M.outputs p=0) (J : Vec k 3 →ₗ[k] Vec k 4) (inj : Function.Injective J)
    (off : p∉J.range) (span : ∀ x,∃ y,∃ a : k,J y+a • p=x) :
    ∃ T : NormalForms k 3 f,(∀ i,T.outputs i=linearPullback J (M.outputs i)) ∧ T.base=∅ := by
  let Q i := linearPullback J (M.outputs i)
  have ind : LinearIndependent k Q := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    apply Fintype.linearIndependent_iff.mp M.independent c _ i
    apply MvPolynomial.funext
    intro x
    obtain ⟨y,a,rfl⟩ := span x
    have val (j : Fin f) : eval (J y+a • p) (M.outputs j)=eval y (Q j) :=
      (congrFun (M.radical_translate rad (J y) a) j).trans (eval_linearPullback J y _).symm
    simpa only [map_sum,smul_eq_C_mul,map_mul,eval_C,map_zero,val] using congrArg (eval y) hc
  let T : NormalForms k 3 f := ⟨Q,fun i ↦ homogeneous_linearPullback J (M.quadratic i),ind,0,isHomogeneous_zero _ _ _⟩
  refine ⟨T,fun _ ↦ rfl,Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro v hv
  have base : M.mapValue (J v.rep)=0 := funext fun i ↦
    (eval_linearPullback J v.rep (M.outputs i)).symm.trans (congrFun (show T.mapValue v.rep=0 from hv) i)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (M.finiteBase_radical_zeroFibre finite np rad base)
  by_cases zero : a=0
  · have nv := v.rep_ne_zero
    exact nv (inj ((zero ▸ ha : (0:k) • p=J v.rep).symm.trans ((zero_smul ..).trans J.map_zero.symm)))
  apply off
  have mem : a • p∈J.range := ha.symm ▸ LinearMap.mem_range_self J v.rep
  simpa only [smul_smul,inv_mul_cancel₀ zero,one_smul] using J.range.smul_mem a⁻¹ mem

end DimensionGrowth.NormalForms
