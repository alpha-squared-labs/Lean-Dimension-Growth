/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputLift
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionRank
import Mathlib.Algebra.MvPolynomial.Rename

/-! Original coordinate sections of an effective quotient. Restricting to
a subset of the variables preserves the actual integral coefficients. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {m n s : ℕ}

/-- Polynomial substitution through two linear maps, over any field. -/
theorem linearPullback_comp_apply (Q : Vec k n →ₗ[k] Vec k m)
    (J : Vec k s →ₗ[k] Vec k n) (F : Poly k m) :
    linearPullback (Q.comp J) F = linearPullback J (linearPullback Q F) := by
  have eq : linearPullback (Q.comp J) = (linearPullback J).comp (linearPullback Q) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [linearPullback,AlgHom.comp_apply,aeval_X,linForm,LinearMap.toMatrix'_comp,
      Matrix.mul_apply,map_sum,map_mul,aeval_C]
    simp only [Finset.sum_mul,Finset.mul_sum,← mul_assoc,MvPolynomial.algebraMap_eq,← map_mul]
    rw [Finset.sum_comm]
  exact DFunLike.congr_fun eq F

/-- Killing the complementary variables is the linear coordinate inclusion
on the nose, including over a finite field. -/
theorem coordinateSection_eq_pullback (a : Fin m ↪ Fin n) (F : Poly k n) :
    killCompl a.injective F = linearPullback (binaryColumnMap a) F := by
  classical
  have eq : killCompl (R:=k) a.injective = linearPullback (binaryColumnMap a) := by
    apply MvPolynomial.algHom_ext
    intro i
    have entry (j : Fin m) : (binaryColumnMap (k:=k) a).toMatrix' i j =
        if i = a j then 1 else 0 := by
      change (Fintype.linearCombination k (fun j : Fin m ↦ (Pi.single (a j) 1 : Vec k n)) (Pi.single j 1)) i = _
      rw [Fintype.linearCombination_apply_single]
      simp [Pi.single_apply]
    by_cases h : i ∈ Set.range a
    · obtain ⟨j,rfl⟩ := h
      simp only [killCompl,linearPullback,aeval_X,dite_eq_left (Set.mem_range_self j),
        Equiv.ofInjective_symm_apply,linForm,entry,a.injective.eq_iff]
      simp [apply_ite,ite_mul]
    · have ne (j : Fin m) : i ≠ a j := fun e ↦ h ⟨j,e.symm⟩
      simp only [killCompl,linearPullback,aeval_X,dite_eq_right h,linForm,entry,ite_eq_right (ne _),map_zero,zero_mul,Finset.sum_const_zero]
  exact DFunLike.congr_fun eq F

/-- A surjective quotient is an isomorphism on a subset of the original
coordinate axes. -/
theorem exists_bijective_coordinateSection (Q : Vec k n →ₗ[k] Vec k m)
    (onto : Function.Surjective Q) :
    ∃ a : Fin m ↪ Fin n, Function.Bijective (Q.comp (binaryColumnMap a)) := by
  classical
  let A := Q.toMatrix'
  have sur : Function.Surjective A.mulVec := fun y ↦ by
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x,(Q.toMatrix'_mulVec x).trans hx⟩
  have ind : LinearIndependent k A.transpose.col := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    change Fintype.card (Fin m) = finrank k (Submodule.span k (Set.range A.row))
    rw [Matrix.finrank_span_range_row, Matrix.mulVec_surjective_iff_rank_eq_card.mp sur]
  obtain ⟨a,nd⟩ := exists_row_minor A.transpose ind
  have det : (A.submatrix id a).det ≠ 0 := by rw [← Matrix.det_transpose]; exact nd
  have read (x : Vec k m) : Q (binaryColumnMap a x) = A.submatrix id a *ᵥ x :=
    (Q.toMatrix'_mulVec _).symm.trans (binaryColumnMap_mulVec a id A x)
  have onto' : Function.Surjective (Q.comp (binaryColumnMap a)) := by
    intro y
    obtain ⟨x,hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))) y
    exact ⟨x,(read x).trans hx⟩
  exact ⟨a,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto',onto'⟩

/-- Once this section has full effective rank, any surjective presentation
of the original polynomial in the same number of variables factors through
the selected section with that section as its own quotient equation. -/
theorem effectiveSection_quotient {F : Poly k n} {G : Poly k m}
    (Q : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective Q)
    (eq : F = linearPullback Q G) (a : Fin m ↪ Fin n)
    (full : effective (killCompl a.injective F) = m) :
    ∃ P : Vec k n →ₗ[k] Vec k m, Function.Surjective P ∧
      F = linearPullback P (killCompl a.injective F) := by
  let B := Q.comp (binaryColumnMap a)
  have sectionEq : killCompl a.injective F = linearPullback B G := by
    rw [coordinateSection_eq_pullback,eq,← linearPullback_comp_apply]
  have inj := fullRank_cubicFrame_injective B G (sectionEq ▸ full)
  let e := LinearEquiv.ofBijective B ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  let P := e.symm.toLinearMap.comp Q
  refine ⟨P,e.symm.surjective.comp onto,?_⟩
  have back : B.comp P = Q := LinearMap.ext fun x ↦ e.apply_symm_apply (Q x)
  rw [sectionEq,← linearPullback_comp_apply,back,← eq]

end DimensionGrowth
