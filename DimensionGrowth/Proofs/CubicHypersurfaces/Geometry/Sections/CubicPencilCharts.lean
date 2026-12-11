/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilPoles
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Homogenization in the first coordinate, the convention of the ruled affine cubic estimate.
Restriction to infinity proves integrality of the surface. Factorization
on a full-degree affine chart lifts back to its projective closure. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k E : Type} [Field k] [Field E] {n d : ℕ}

def firstChart (c : k) : Poly k (n+1) →ₐ[k] Poly k n := aeval (Fin.cons (C c) X)

theorem firstChart_eval (c : k) (F : Poly k (n+1)) (x : Vec k n) :
    eval x (firstChart c F) = eval (Fin.cons c x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [firstChart]
  | add F H f h => simp only [map_add,f,h]
  | mul_X F i f =>
    simp only [map_mul,f,eval_X]
    congr 1
    cases i using Fin.cases <;> simp [firstChart]

theorem firstChart_singular (F : Poly k (n+1)) (c : k) (x : Vec k n)
    (sing : Fin.cons c x ∈ singularCone F) : x ∈ singularCone (firstChart c F) := by
  refine ⟨(firstChart_eval ..).trans sing.1,fun i ↦ ?_⟩
  have deriv : pderiv i (firstChart c F) = firstChart c (pderiv i.succ F) := by
    rw [firstChart,pderiv_aeval,Fin.sum_univ_succ]
    simp [pderiv_X,Pi.single_apply]
  rw [deriv,firstChart_eval]
  exact sing.2 _

theorem firstChart_map (ι : k →+* E) (c : k) (F : Poly k (n+1)) :
    MvPolynomial.map ι (firstChart c F) = firstChart (ι c) (MvPolynomial.map ι F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [firstChart]
  | add F H f h => simp only [map_add,f,h]
  | mul_X F i f =>
    simp only [map_mul,map_X,f]
    congr 1
    cases i using Fin.cases <;> simp [firstChart]

theorem homogenized_homogeneous (f : Poly k n) (d : ℕ) : (homogenized f d).IsHomogeneous d := by
  apply (homogeneousSubmodule (Fin (n+1)) k d).sum_mem
  intro t ht
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (n+1)) (d-t)).mul
    (IsHomogeneous.rename_isHomogeneous (f := Fin.succ) (homogeneousComponent_mem t f))
  rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp ht))] at h

theorem homogenized_map (ι : k →+* E) (f : Poly k n) (d : ℕ) :
    MvPolynomial.map ι (homogenized f d) = homogenized (MvPolynomial.map ι f) d := by
  simp only [homogenized,map_sum,map_mul,map_pow,map_X,map_rename,boundary_map_homogeneousComponent]

theorem homogenized_atOne (f : Poly k n) (hd : f.totalDegree ≤ d) (x : Vec k n) :
    eval (Fin.cons (1:k) x) (homogenized f d) = eval x f := by
  have sum : ∑ t ∈ Finset.range (d+1), homogeneousComponent t f = f := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hd)),sum_homogeneousComponent]
    intro i _ h
    exact homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using h)
  simp only [homogenized,map_sum,map_mul,map_pow,eval_X,Fin.cons_zero,one_pow,one_mul,eval_rename]
  exact (map_sum ..).symm.trans (congrArg (eval x) sum)

theorem homogenized_atZero (f : Poly k n) (d : ℕ) (x : Vec k n) :
    eval (Fin.cons (0:k) x) (homogenized f d) = eval x (homogeneousComponent d f) := by
  rw [homogenized,map_sum,Finset.sum_eq_single d]
  · simp [eval_rename,Function.comp_def]
  · intro t ht ne
    have lt : t < d := by have := Finset.mem_range.mp ht; omega
    simp [zero_pow (Nat.sub_ne_zero_of_lt lt)]
  · simp

private theorem homogeneous_ext_firstChart [Infinite k] {F H : Poly k (n+1)}
    (hf : F.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (agree : ∀ x : Vec k n, eval (Fin.cons (1:k) x) F = eval (Fin.cons (1:k) x) H) : F = H := by
  apply mul_right_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin (n+1)))
  apply MvPolynomial.funext
  intro y
  simp only [map_mul,eval_X]
  by_cases z : y 0 = 0
  · simp [z]
  let t := (y 0)⁻¹
  have atOne : (t • y) 0 = 1 := inv_mul_cancel₀ z
  have e := agree (Fin.tail (t • y))
  rw [← atOne,Fin.cons_self_tail,hf.eval_smul,hh.eval_smul] at e
  exact congrArg (· * y 0) (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero z)) e)

theorem homogenized_firstChart [Infinite k] {F : Poly k (n+1)} (hom : F.IsHomogeneous d) :
    (firstChart 1 F).totalDegree ≤ d ∧ homogenized (firstChart 1 F) d = F := by
  have upper := totalDegree_aeval_le (D := 1) F (f := Fin.cons (C (1:k)) (X : Fin n → Poly k n))
    (fun j _ ↦ by cases j using Fin.cases <;> simp)
  have le : (firstChart 1 F).totalDegree ≤ d := (upper.trans_eq (mul_one _)).trans hom.totalDegree_le
  exact ⟨le,homogeneous_ext_firstChart (homogenized_homogeneous ..) hom
    (fun x ↦ (homogenized_atOne _ le x).trans (firstChart_eval ..))⟩

/-- An affine factorization of a polynomial of full degree would give a
factorization of the irreducible homogeneous equation in the same degree. -/
theorem firstChart_irreducible [Infinite k] {F : Poly k (n+1)} (hom : F.IsHomogeneous d)
    (irr : Irreducible F) (positive : 0 < d) (full : (firstChart 1 F).totalDegree = d) :
    Irreducible (firstChart 1 F) := by
  have nz : firstChart 1 F ≠ 0 := by intro e; simp [e] at full; omega
  refine ⟨fun u ↦ (Nat.ne_of_gt positive) (full.symm.trans (isUnit_iff_totalDegree_of_isReduced.mp u).2),?_⟩
  intro a b fac
  have prod : a*b ≠ 0 := fac ▸ nz
  have sum := (totalDegree_mul_of_isDomain (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)).symm
  rw [← fac,full] at sum
  let A := homogenized a a.totalDegree
  let D := homogenized b b.totalDegree
  have lift : F = A*D := by
    apply homogeneous_ext_firstChart hom (sum ▸ ((homogenized_homogeneous ..).mul (homogenized_homogeneous ..)))
    intro x
    rw [← firstChart_eval,fac,map_mul,map_mul,homogenized_atOne _ le_rfl,homogenized_atOne _ le_rfl]
  have recover (p : Poly k n) : firstChart 1 (homogenized p p.totalDegree) = p :=
    MvPolynomial.funext fun x ↦ (firstChart_eval ..).trans (homogenized_atOne p le_rfl x)
  exact (irr.isUnit_or_isUnit lift).imp
    (fun h ↦ recover a ▸ h.map (firstChart (1:k))) (fun h ↦ recover b ▸ h.map (firstChart (1:k)))

/-- If the restriction of a cubic to a linear section is irreducible
of degree three, a linear-times-quadratic factorization upstairs is impossible. -/
theorem cubic_irreducible_of_linearSection {m : ℕ} (J : Vec k m →ₗ[k] Vec k n)
    {F : Poly k n} (hom : F.IsHomogeneous 3) (irr : Irreducible (linearPullback J F)) :
    Irreducible F := by
  have nz : F ≠ 0 := fun e ↦ irr.ne_zero (e ▸ map_zero _)
  by_contra red
  obtain ⟨L,Q,hl,hq,_,fac⟩ := linearQuadricProduct hom nz red
  have prod := (congrArg (linearPullback J) fac).trans (map_mul (linearPullback J) L Q)
  have nprod := prod ▸ irr.ne_zero
  rcases irr.isUnit_or_isUnit prod with u | u
  · have := (isUnit_iff_totalDegree_of_isReduced.mp u).2
    rw [(homogeneous_linearPullback J hl).totalDegree (left_ne_zero_of_mul nprod)] at this
    omega
  · have := (isUnit_iff_totalDegree_of_isReduced.mp u).2
    rw [(homogeneous_linearPullback J hq).totalDegree (right_ne_zero_of_mul nprod)] at this
    omega

end DimensionGrowth
