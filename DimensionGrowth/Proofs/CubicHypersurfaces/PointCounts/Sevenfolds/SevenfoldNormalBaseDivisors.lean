/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldEssentialNormalQuadrics
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units

/-! A nonconstant common divisor of at least four independent quaternary
quadrics forces Jacobian rank four. This excludes any divisorial base
locus in the linear fourfold branch of the cubic sevenfold classification. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {f : ℕ}

private theorem linearFactor_jacobianRank (M : NormalForms k 4 f) (a : Vec k 4)
    (b : Fin f → Vec k 4) (forms : ∀ i,M.outputs i=linForm a*linForm (b i))
    (z : Vec k 4) (nz : a ⬝ᵥ z≠0) : (jacobian M.outputs z).rank=f := by
  classical
  let C₁ := Fintype.linearCombination k (X : Fin 4 → Poly k 4)
  let mult := (LinearMap.mulLeft k (linForm a)).comp C₁
  have made : mult ∘ b=M.outputs := by
    funext i
    rw [forms]
    change linForm a*C₁ (b i)=_
    simp [C₁,Fintype.linearCombination_apply,linForm,smul_eq_C_mul]
  have ind : LinearIndependent k b := LinearIndependent.of_comp mult (made ▸ M.independent)
  let D : Vec k 4 →ₗ[k] Vec k 4 := (a ⬝ᵥ z) • LinearMap.id+
    (dotProductEquiv k (Fin 4) z).smulRight a
  have value (x : Vec k 4) : D x=(a ⬝ᵥ z) • x + (z ⬝ᵥ x) • a := rfl
  have inject : D.ker=⊥ := LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    have proj := congrArg (z ⬝ᵥ ·) hx
    rw [value,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dotProduct_comm z a,dotProduct_zero] at proj
    have vanish : z ⬝ᵥ x=0 := by
      have eq : (2:k)*(a ⬝ᵥ z)*(z ⬝ᵥ x)=0 := by linear_combination proj
      exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) nz)
    rw [value,vanish,zero_smul,add_zero] at hx
    exact (smul_eq_zero.mp hx).resolve_left nz)
  have row : (jacobian M.outputs z).row=D ∘ b := by
    funext i j
    change eval z (pderiv j (M.outputs i))=(D (b i)) j
    rw [forms,pderiv_mul,pderiv_linForm,pderiv_linForm,value]
    have ev (v : Vec k 4) : eval z (linForm v)=v ⬝ᵥ z := by simp [linForm,dotProduct]
    simp only [map_add,map_mul,eval_C,ev,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [dotProduct_comm z (b i)]
    ring
  have rank := finrank_span_eq_card (ind.map' D inject)
  rwa [←row,Matrix.finrank_span_range_row,Fintype.card_fin] at rank

/-- If the Jacobian of at least four independent quaternary quadrics
has rank at most three everywhere, every common polynomial divisor
is a unit. No homogeneity is assumed for the proposed divisor. -/
theorem quaternaryQuadrics_noCommonDivisor (M : NormalForms k 4 f) (large : 4≤f)
    (rank : ∀ z,(jacobian M.outputs z).rank≤3) (D : Poly k 4) (divides : ∀ i,D∣M.outputs i) :
    IsUnit D := by
  classical
  let j : Fin f := ⟨0,by omega⟩
  have nz : D≠0 := by
    intro zero
    exact M.independent.ne_zero j (zero_dvd_iff.mp (zero ▸ divides j))
  by_contra nonunit
  have pos : D.totalDegree≠0 := fun zero ↦ nonunit ((isUnit_iff_totalDegree_eq_zero nz).mpr zero)
  choose g factor using divides
  have deg (i) : D.totalDegree+(g i).totalDegree=2 := by
    have nonzero : D*g i≠0 := factor i ▸ M.independent.ne_zero i
    rw [←totalDegree_mul_of_isDomain nz (right_ne_zero_of_mul nonzero),←factor]
    exact (M.quadratic i).totalDegree (M.independent.ne_zero i)
  have one : D.totalDegree=1 := by
    by_contra ne
    have inc : Submodule.span k (Set.range M.outputs)≤k ∙ D := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have eq := totalDegree_eq_zero_iff_eq_C.mp (show (g i).totalDegree=0 by have := deg i; omega)
      exact Submodule.mem_span_singleton.mpr ⟨_,by rw [smul_eq_C_mul,←eq,mul_comm,←factor]⟩
    have le := Submodule.finrank_mono inc
    rw [finrank_span_singleton nz,finrank_span_eq_card M.independent,Fintype.card_fin] at le
    omega
  obtain ⟨a,na,affine⟩ := affine_linear_of_degree_one D one
  have lin : (linForm a).IsHomogeneous 1 := (homogeneousSubmodule (Fin 4) k 1).sum_mem
    fun i _ ↦ (isHomogeneous_X k i).C_mul _
  have split (i : Fin f) : ∃ b : Vec k 4,M.outputs i=linForm a*linForm b := by
    have d := deg i
    have top := congrArg (homogeneousComponent 2) ((factor i).trans (mul_comm ..))
    rw [homogeneousComponent_eq_self (M.quadratic i),affine,mul_add,map_add,
      component_mul_form (isHomogeneous_C _ _),component_mul_form lin] at top
    simp only [Nat.zero_le,ite_true,Nat.sub_zero,homogeneousComponent_eq_zero 2 (g i) (by omega),
      zero_mul,zero_add,Nat.reduceLeDiff,Nat.reduceSub] at top
    obtain ⟨b,hb⟩ := homogeneous_one (homogeneousComponent_mem 1 (g i))
    exact ⟨b,by simpa only [hb,mul_comm] using top⟩
  choose b forms using split
  obtain ⟨i,ni⟩ := Function.ne_iff.mp na
  let z : Vec k 4 := Pi.single i 1
  have active : a ⬝ᵥ z≠0 := by simpa [z] using ni
  have full := linearFactor_jacobianRank M a b forms z active
  have three := rank z
  omega

/-- The actual normal system supplied by a linear four-dimensional
singular component uses four variables, has positive-dimensional
general fibres, and its base has no divisorial component. -/
theorem sevenfold_linearSpan_normalBase {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    ∃ s, ∃ M : NormalForms (Alg K) 4 s, M.hasModel (geometric F) ∧ (s=4 ∨ s=5) ∧
      (∀ y,(jacobian M.outputs y).rank≤3) ∧ ¬M.genericallyFinite ∧
      (∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0) ∧
      ∀ D,(∀ i,D∣M.outputs i) → IsUnit D := by
  obtain ⟨s,M,model,outputs,rank,fib,essential⟩ := sevenfold_linearSpan_essentialNormals geo large image sing span
  exact ⟨s,M,model,outputs,rank,fib,essential,quaternaryQuadrics_noCommonDivisor M (by omega) rank⟩

end DimensionGrowth
