/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelVectors
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The coefficients of a translated ternary conic yield five independent
kernel vectors on a fixed grid in the original coordinates. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

private def kernelForms (A : Mat k 3) : Fin 5 → Poly k 4 :=
  Fin.cons ((X 0)^2) (Fin.cons (rename Fin.succ (flagFrameQuadric A))
    (fun i ↦ C (-2:k)*X 0*∑ j, C (A i j)*X j.succ))

omit [CharZero k] in
private theorem kernelForms_degree (A : Mat k 3) (i : Fin 5) : (kernelForms A i).totalDegree≤2 := by
  cases i using Fin.cases with
  | zero => simp [kernelForms]
  | succ i =>
    cases i using Fin.cases with
    | zero => exact (totalDegree_rename_le _ _).trans (flagFrameQuadric_degree A)
    | succ j =>
      change (C (-2:k)*X 0*∑ i, C (A j i)*X i.succ).totalDegree≤2
      apply (totalDegree_mul ..).trans
      have linear : (∑ i, C (A j i)*X (Fin.succ i)).totalDegree≤1 :=
        totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simp)
      exact Nat.add_le_add ((totalDegree_mul ..).trans (by simp : (C (-2:k) : Poly k 4).totalDegree+(X (0:Fin 4) : Poly k 4).totalDegree≤1)) linear

private theorem kernelForms_eval (A : Mat k 3) (t : Vec k 4) (s : t 0≠0) :
    (fun i ↦ eval t (kernelForms A i))=t 0^2 • planeConicKernelVector A ((t 0)⁻¹ • Fin.tail t) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [kernelForms,planeConicKernelVector]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change eval t (rename Fin.succ (flagFrameQuadric A))=t 0^2*quad A ((t 0)⁻¹ • Fin.tail t)
      rw [eval_rename,flagFrameQuadric_eval]
      change quad A (Fin.tail t)=t 0^2*(((t 0)⁻¹ • Fin.tail t) ⬝ᵥ A*ᵥ((t 0)⁻¹ • Fin.tail t))
      rw [mulVec_smul,dotProduct_smul,smul_dotProduct]
      simp only [smul_eq_mul]
      change quad A (Fin.tail t)=t 0^2*((t 0)⁻¹*((t 0)⁻¹*quad A (Fin.tail t)))
      field_simp
    | succ j =>
      change eval t (C (-2:k)*X 0*∑ i, C (A j i)*X i.succ)=t 0^2*((-2:k)*(A*ᵥ((t 0)⁻¹ • Fin.tail t)) j)
      simp only [map_mul,map_sum,eval_C,eval_X,mulVec_smul,Pi.smul_apply,smul_eq_mul]
      change -2*t 0*(A*ᵥ(Fin.tail t)) j=t 0^2*(-2*((t 0)⁻¹*(A*ᵥ(Fin.tail t)) j))
      field_simp

/-- The four values 0,1,2,3 suffice in each original coordinate. The
normal projection and the conic may be defined over an extension. -/
theorem planeConicKernelVector_grid (A : Mat k 3) (sym : A.IsSymm) (full : 3≤A.rank)
    (N : Vec k n →ₗ[k] Vec k 4) (onto : Function.Surjective N) :
    ∃ g : Fin 5 → Fin n → Fin 4,
      let t (i) := N (fun j ↦ ((g i j).val:k))
      (∀ i,t i 0≠0) ∧
      Submodule.span k (Set.range (fun i ↦ planeConicKernelVector A ((t i 0)⁻¹ • Fin.tail (t i))))=⊤ := by
  classical
  let t (g : Fin n → Fin 4) := N (fun j ↦ ((g j).val:k))
  let I := {g : Fin n → Fin 4 // t g 0≠0}
  let v (g : I) := planeConicKernelVector A ((t g.val 0)⁻¹ • Fin.tail (t g.val))
  have spans : Submodule.span k (Set.range v)=⊤ := by
    by_contra small
    obtain ⟨f,nf,inside⟩ := (Submodule.span k (Set.range v)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr small)
    let a := (dotProductEquiv k (Fin 5)).symm f
    let P : Poly k 4 := X 0 * ∑ i,C (a i)*kernelForms A i
    let Q := linearPullback N P
    have ev (x : Vec k n) (s : N x 0≠0) : eval x Q=(N x 0)^3*f (planeConicKernelVector A ((N x 0)⁻¹ • Fin.tail (N x))) := by
      change eval x (linearPullback N P)=_
      rw [eval_linearPullback]
      simp only [P,map_mul,eval_X,map_sum,eval_C]
      have eq := kernelForms_eval A (N x) s
      simp_rw [show ∀ i,eval (N x) (kernelForms A i)=(N x 0)^2*planeConicKernelVector A ((N x 0)⁻¹ • Fin.tail (N x)) i from fun i ↦ congrFun eq i]
      rw [←(dotProductEquiv k (Fin 5)).apply_symm_apply f]
      change _=(N x 0)^3*∑ i,a i*_
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have zero : Q=0 := by
      by_contra nz
      have quadratic : (∑ i,C (a i)*kernelForms A i).totalDegree≤2 :=
        totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simpa using kernelForms_degree A i)
      have deg : Q.totalDegree≤3 := (linearPullback_totalDegree_le ..).trans ((totalDegree_mul ..).trans
        (Nat.add_le_add (totalDegree_X (R:=k) (0:Fin 4)).le quadratic))
      obtain ⟨g,hit⟩ := boundedPolynomialValue Q nz deg
      apply hit
      by_cases s : t g 0=0
      · change eval _ (linearPullback N P)=0
        rw [eval_linearPullback,show P=_ from rfl,map_mul,eval_X,show N _ 0=0 from s,zero_mul]
      · rw [ev _ s,show f (v ⟨g,s⟩)=0 from inside (Submodule.subset_span (Set.mem_range_self _)),mul_zero]
    obtain ⟨z,sp⟩ := planeConicKernelVector_five A sym full
    have all : ⊤≤f.ker := by
      rw [←sp]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨x,hx⟩ := onto (Fin.cons 1 (z i))
      have h := ev x (by simp [hx])
      rw [zero,map_zero,hx] at h
      simpa using h.symm
    apply nf
    ext x
    exact all Submodule.mem_top
  obtain ⟨ι,u,_,span,ind⟩ := exists_linearIndependent' k v
  let : Finite ι := ind.finite
  let := Fintype.ofFinite ι
  have card := finrank_span_eq_card ind
  rw [span,spans,finrank_top,finrank_fin_fun] at card
  let e := (Fintype.equivFinOfCardEq card.symm).symm
  refine ⟨fun i ↦ (u (e i)).val,fun i ↦ (u (e i)).property,?_⟩
  change Submodule.span k (Set.range (fun i ↦ v (u (e i))))=⊤
  have same : Set.range (fun i : Fin 5 ↦ v (u (e i)))=Set.range (v ∘ u) := by
    ext y
    exact ⟨fun ⟨i,eq⟩ ↦ ⟨e i,eq⟩,fun ⟨i,eq⟩ ↦ ⟨e.symm i,by simpa using eq⟩⟩
  rw [same,span,spans]

end DimensionGrowth
