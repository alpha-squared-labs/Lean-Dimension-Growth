/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.RepeatedBoundaryDimension
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Reducedness and effective dimension of a cubic from its geometric
singular cone in characteristic different from two and three. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- The top terms of any nontrivial square divisor of a homogeneous
cubic give a repeated homogeneous linear factor. This works in the
chosen coordinates even when the original divisor has a constant term. -/
private theorem cubicSquareFactor {k : Type} [Field k] [Infinite k] [NeZero (2:k)] [NeZero (3:k)] {m : ℕ} {G : Poly k m}
    (hom : G.IsHomogeneous 3) (nz : G ≠ 0) (bad : ¬Squarefree G) :
    ∃ W L : Poly k m, W.IsHomogeneous 1 ∧ L.IsHomogeneous 1 ∧ G = W^2*L := by
  classical
  obtain ⟨P,fail⟩ := not_forall.mp bad
  obtain ⟨dvd,nu⟩ := not_imp.mp fail
  obtain ⟨D,eq⟩ := dvd
  have prod : P*P*D ≠ 0 := eq ▸ nz
  have np := left_ne_zero_of_mul (left_ne_zero_of_mul prod)
  have nd := right_ne_zero_of_mul prod
  have positive : 0 < P.totalDegree := by
    by_contra! le
    have c := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero le)
    have nc : P.coeff 0 ≠ 0 := fun z ↦ np (by rw [c,z,map_zero])
    exact nu (c ▸ nc.isUnit.map C)
  have degrees := congrArg totalDegree eq
  rw [hom.totalDegree nz,totalDegree_mul_of_isDomain (mul_ne_zero np np) nd,
    totalDegree_mul_of_isDomain np np] at degrees
  obtain ⟨u,_,pu⟩ := affine_linear_of_degree_one P (by omega)
  obtain ⟨v,_,dv⟩ := affine_linear_of_degree_one D (by omega)
  obtain ⟨b,pform⟩ : ∃ b : k, P=C b+linForm u := ⟨_,pu⟩
  obtain ⟨d,dform⟩ : ∃ d : k, D=C d+linForm v := ⟨_,dv⟩
  have linear (a : Vec k m) : (linForm a).IsHomogeneous 1 :=
    (homogeneousSubmodule (Fin m) k 1).sum_mem fun i _ ↦ (isHomogeneous_X k i).C_mul _
  refine ⟨linForm u,linForm v,linear u,linear v,MvPolynomial.funext fun x ↦ ?_⟩
  have samples (t : k) := congrArg (eval (t • x)) eq
  simp only [pform,dform,map_mul,map_add,eval_C,hom.eval_smul,(linear u).eval_smul,(linear v).eval_smul,
    pow_one] at samples
  simp only [map_mul,map_pow]
  apply mul_left_cancel₀ (mul_ne_zero (NeZero.ne (2:k)) (NeZero.ne (3:k)))
  linear_combination samples 2 - 3*samples 1 + 3*samples 0 - samples (-1)

/-- A cubic with singular locus of affine codimension at least two is
squarefree. Its vector vertex has at most the dimension of its singular cone. -/
theorem cubic_reducedEffective_of_singularBound {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    {n d : ℕ} {G : Poly k n} (hom : G.IsHomogeneous 3) (small : affineDim (singularCone G)≤(d:ℕ))
    (gap : d+2≤n) : Squarefree G ∧ n-d≤effective G := by
  have nz : G≠0 := by
    rintro rfl
    have eq : singularCone (0 : Poly k n)=Set.univ := by ext; simp [singularCone]
    rw [eq,affineDim_univ] at small
    have ne : n≤d := by exact_mod_cast small
    omega
  constructor
  · by_contra bad
    obtain ⟨W,L,hw,_,eq⟩ := cubicSquareFactor hom nz bad
    obtain ⟨v,rfl⟩ := homogeneous_one hw
    have nv : v≠0 := fun h ↦ nz (by simpa [h,linForm] using eq)
    let f := dotProductEquiv k (Fin n) v
    have rank := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k (Fin n)).map_ne_zero_iff.mpr nv)
    have sub : (f.ker:Set (Vec k n))⊆singularCone G := by
      intro x hx
      have z : eval x (linForm v)=0 := by simpa [linForm,dotProduct] using (show v ⬝ᵥ x=0 from hx)
      simp [eq,singularCone,sq,z]
    have bound := (affineDim_mono sub).trans small
    rw [subspace_affineDim] at bound
    have le : finrank k f.ker≤d := by exact_mod_cast bound
    change finrank k f.ker+1=finrank k (Vec k n) at rank
    rw [Module.finrank_fin_fun] at rank
    omega
  · let V := (Fintype.linearCombination k (fun i ↦ pderiv i G)).ker
    have sub : (V:Set (Vec k n))⊆singularCone G := by
      intro v hv
      have eq : polar G v=0 := hv
      have matrix : hessian G v=0 := by
        rw [←cubicHessianMap_apply hom]
        change quadricHessian k n (polar G v)=0
        rw [eq,map_zero]
      have self := cubicHessian_mul_self hom v
      rw [matrix,zero_mulVec] at self
      have grad := (smul_eq_zero.mp self.symm).resolve_left (NeZero.ne (2:k))
      have entries (i) : eval v (pderiv i G)=0 := congrFun grad i
      have euler := congrArg (eval v) hom.sum_X_mul_pderiv
      simp only [map_sum,map_mul,entries,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] at euler
      exact ⟨(mul_eq_zero.mp euler.symm).resolve_left (NeZero.ne (3:k)),entries⟩
    have bound := (affineDim_mono sub).trans small
    rw [subspace_affineDim] at bound
    have le : finrank k V≤d := by exact_mod_cast bound
    have rank : effective G+finrank k V=n := (vertex_kernel_rank G).2
    omega

end DimensionGrowth
