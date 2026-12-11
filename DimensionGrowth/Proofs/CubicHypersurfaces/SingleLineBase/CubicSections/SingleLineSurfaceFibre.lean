/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternarySurfaceFibreConic
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! A plane contracted by five quaternary quadratic outputs is a marked
double-line plane when the projective base consists of one line. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k]

/-- If all geometric zeros of a nonzero homogeneous quadric belong to a
proper linear subspace, that quadric is a scalar times a single square. -/
theorem ternaryQuadric_square_of_zeros {Q : Poly k 3} (hom : Q.IsHomogeneous 2)
    (U : Submodule k (Vec k 3)) (proper : U≠⊤) (roots : ∀ x,eval x Q=0 → x∈U) :
    ∃ (v : Vec k 3) (c : k),v≠0 ∧ c≠0 ∧ ∀ x,eval x Q=c*(v ⬝ᵥ x)^2 := by
  classical
  obtain ⟨f,nf,sub⟩ := U.exists_le_ker_of_lt_top proper.lt_top
  let l := functionalPolynomial f
  have nl : l≠0 := by
    intro zero
    apply nf
    apply LinearMap.ext
    intro x
    change f x=0
    rw [←eval_functionalPolynomial,show functionalPolynomial f=0 from zero,map_zero]
  have one := (functionalPolynomial_hom f).totalDegree nl
  have prime : Prime l := (irreducible_of_totalDegree_eq_one one (by
    intro a h
    apply isUnit_iff_ne_zero.mpr
    rintro rfl
    exact nl (MvPolynomial.ext l 0 fun d ↦ by simpa using h d))).prime
  let I := Ideal.span {Q}
  have mem : l∈vanishingIdeal k (zeroLocus k I) := by
    rintro x hx
    change eval x l=0
    exact (eval_functionalPolynomial ..).trans (sub (roots x (hx Q (Ideal.mem_span_singleton_self _))))
  rw [vanishingIdeal_zeroLocus_eq_radical] at mem
  obtain ⟨N,div⟩ := mem
  obtain ⟨d,_,assoc⟩ := (dvd_prime_pow prime N).mp (Ideal.mem_span_singleton.mp div)
  obtain ⟨u,eq⟩ := assoc.symm
  obtain ⟨c,nc,unit⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have formula : Q=l^d*C c := eq.symm.trans (congrArg (l^d*·) unit)
  have cp := isUnit_iff_ne_zero.mp nc
  have nq : Q≠0 := formula ▸ mul_ne_zero (pow_ne_zero d nl) (C_ne_zero.mpr cp)
  have ld := (functionalPolynomial_hom f).pow d
  have deg : (l^d).totalDegree=d := by simpa using ld.totalDegree (pow_ne_zero d nl)
  have two := hom.totalDegree nq
  rw [formula,totalDegree_mul_of_isDomain (pow_ne_zero d nl) (C_ne_zero.mpr cp),deg,totalDegree_C,add_zero] at two
  let v := (dotProductEquiv k _).symm f
  have ev (x) : v ⬝ᵥ x=f x := DFunLike.congr_fun ((dotProductEquiv k _).apply_symm_apply f) x
  have nv : v≠0 := (dotProductEquiv k _).symm.map_ne_zero_iff.mpr nf
  refine ⟨v,c,nv,cp,fun x ↦ ?_⟩
  rw [formula,two,map_mul,map_pow,eval_C,ev,show eval x l=f x from eval_functionalPolynomial ..,mul_comm]

/-- The exhibited matrix has rank exactly one. The large fibre is the
actual affine fibre at y. The resulting divisibility holds on the full
plane, with its scheme-theoretic double line. -/
theorem singleLine_surfaceFibre_doubleLine (M : NormalForms k 4 5) (line : singleLine M.base)
    (y : Vec k 5) (ny : y≠0) (dim : 2≤affineDim (M.fiber y)) :
    ∃ (J : Vec k 3 →ₗ[k] Vec k 4) (A : Mat k 3),Function.Injective J ∧ A.IsSymm ∧ A.rank=1 ∧
      ∀ i,∃ c : k,∀ x,eval (J x) (M.outputs i)=c*quad A x := by
  obtain ⟨i,J,hi,inject,rel⟩ := quaternarySurfaceFibre_proportionalPlane M y ny dim
  let Q := linearPullback J (M.outputs i)
  obtain ⟨V,dv,base⟩ := normalForms_singleLine_zeroFiber M line
  let U := V.comap J
  have proper : U≠⊤ := by
    intro full
    have inside : J.range≤V := by
      rintro _ ⟨x,rfl⟩
      exact (show x∈U from full ▸ Submodule.mem_top)
    have d := Submodule.finrank_mono inside
    rw [LinearMap.finrank_range_of_inj inject,finrank_fin_fun,dv] at d
    omega
  obtain ⟨v,c,nv,_,square⟩ := ternaryQuadric_square_of_zeros (homogeneous_linearPullback J (M.quadratic i)) U proper
    (fun x z ↦ by
      change J x∈(V:Set _)
      rw [←base]
      apply funext
      intro j
      exact (mul_eq_zero.mp ((rel j x).trans (by rw [z,mul_zero]))).resolve_left hi)
  let A := vecMulVec v v
  have rk : A.rank≠0 := by
    intro zero
    obtain ⟨j,nj⟩ := Function.ne_iff.mp nv
    have bot := Submodule.finrank_eq_zero.mp (A.finrank_span_range_row.trans zero)
    have mem : A.row j∈Submodule.span k (Set.range A.row) := Submodule.subset_span (Set.mem_range_self j)
    rw [bot] at mem
    exact (mul_ne_zero nj nj) (congrFun (show A.row j=0 from mem) j)
  have qa (x) : quad A x=(v ⬝ᵥ x)^2 := by
    change x ⬝ᵥ (vecMulVec v v *ᵥ x)=_
    rw [vecMulVec_mulVec,dotProduct_smul,dotProduct_comm x v,pow_two]
    rfl
  refine ⟨J,A,inject,IsSymm.ext (fun _ _ ↦ mul_comm ..),le_antisymm (rank_vecMulVec_le ..)
    (Nat.one_le_iff_ne_zero.mpr rk),fun j ↦ ⟨(y i)⁻¹*y j*c,fun x ↦ ?_⟩⟩
  have e := rel j x
  rw [show eval x Q=c*(v ⬝ᵥ x)^2 from square x,←qa] at e
  field_simp [hi]
  linear_combination e

theorem singleLine_surfaceFibre_vanishesOnPlaneConic (M : NormalForms k 4 5) (line : singleLine M.base)
    (y : Vec k 5) (ny : y≠0) (dim : 2≤affineDim (M.fiber y)) : M.vanishesOnPlaneConic 1 := by
  obtain ⟨J,A,inj,sym,rk,model⟩ := singleLine_surfaceFibre_doubleLine M line y ny dim
  exact ⟨J,A,inj,sym,rk.ge,model⟩

end DimensionGrowth
