/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.ComponentDegrees
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.MvPolynomial.Finrank

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.HypersurfaceSection
public import DimensionGrowth.Sharp.ConicDichotomy
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import Mathlib.Tactic

/-! Exact endpoint. Adapted from HypersurfaceSection. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpConic


variable {K : Type} [Field K] [NumberField K]
def conicsInPlane (F : Poly K 4) (U : Submodule K (Vec K 4)) :=
  {I : Ideal (Poly K 4) | IsProjectiveIdeal I ∧ DimDegree I 1 2 ∧ F ∈ I ∧
    ∃ y : Vec K 4, y ≠ 0 ∧ U = plane y ∧ linForm y ∈ I}

omit [NumberField K] in
theorem incomparable {I J : Ideal (Poly K 4)} (pi : IsProjectiveIdeal I) (di : DimDegree I 1 2)
    (pj : IsProjectiveIdeal J) (dj : DimDegree J 1 2) (le : I ≤ J) : I = J := by
  let _ : I.IsPrime := pi.2.1
  by_contra ne
  obtain ⟨g,hp,hj⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le ne)
  have ng : Ideal.Quotient.mk I g ≠ 0 := fun h ↦ hj (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective le)
    (mem_nonZeroDivisors_of_ne_zero ng)
    (show Ideal.Quotient.factor le (Ideal.Quotient.mk I g) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  rw [coneDimension_of_dimDegree _ pi di,coneDimension_of_dimDegree _ pj dj] at h
  norm_num at h

theorem sameEquation {y z : Vec K 4} (_ny : y ≠ 0) (nz : z ≠ 0) (same : plane y = plane z)
    {I : Ideal (Poly K 4)} (hz : linForm z ∈ I) : linForm y ∈ I := by
  have le : K ∙ z = coordinateAnnihilator (plane y) := by
    rw [same]
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((mem_coordinateAnnihilator _ _).mpr fun _ h ↦ h))
    · rw [finrank_span_singleton nz]
      have hr := coordinateAnnihilator_rank (plane z)
      rw [dimension nz] at hr
      exact Nat.add_left_cancel (show 3 + 1 = 3 + _ from hr.symm)
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (show y ∈ K ∙ z from le.ge
    ((mem_coordinateAnnihilator _ _).mpr fun _ h ↦ h))
  rw [←eq]
  have e : linForm (a • z) = C a * linForm z := by simp [linForm,Finset.mul_sum,mul_assoc]
  rw [e]
  exact I.mul_mem_left _ hz

theorem twoConics {F : Poly K 4} (geo : geoForm 4 F) (U : Submodule K (Vec K 4)) :
    CardBound (conicsInPlane F U) 2 := by
  classical
  let X := conicsInPlane F U
  have bound (S : Set (Ideal (Poly K 4))) (sub : S ⊆ X) (fin : S.Finite) : S.ncard ≤ 2 := by
    let _ := fin.fintype
    rcases S.eq_empty_or_nonempty with rfl|⟨I,hI⟩
    · simp
    obtain ⟨y,ny,he,_⟩ := (sub hI).2.2.2
    let J := Ideal.span {F}
    have hom : (linForm y).IsHomogeneous 1 :=
      (homogeneousSubmodule (Fin 4) K 1).sum_mem fun i _ ↦ (isHomogeneous_X K i).C_mul _
    have nz : linForm y ≠ 0 := by
      intro zero
      apply ny
      funext i
      have eq := congrArg (eval (Pi.single i (1:K))) zero
      simpa [linForm,Pi.single_apply,mul_ite] using eq
    have proper : linForm y ∉ J := by
      intro mem
      have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nz
      rw [geo.1.totalDegree geo.irreducible.ne_zero,hom.totalDegree nz] at le
      omega
    have below (u : S) : J ⊔ Ideal.span {linForm y} ≤ u.val := by
      obtain ⟨_,_,f,z,nz',eq,h⟩ := sub u.property
      exact sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr f)) (Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr (sameEquation ny nz' (he.symm.trans eq) h)))
    have total := section_componentDegree_bound (d:=1) J
      (projectiveIdeal_of_irreducibleForm geo.1 geo.irreducible (by decide))
      (hypersurface_dimDegree geo.1 geo.irreducible.ne_zero (by decide)) hom proper (by decide)
      (fun u : S ↦ u.val) below (fun u ↦ (sub u.property).1)
      (fun i j ne le ↦ ne (Subtype.ext (incomparable (sub i.property).1 (sub i.property).2.1
        (sub j.property).1 (sub j.property).2.1 le))) (fun _ ↦ 2) (fun i ↦ (sub i.property).2.1)
    simp at total
    omega
  have fin : X.Finite := by
    by_contra inf
    obtain ⟨T,sub,f,c⟩ := Set.Infinite.exists_subset_ncard_eq inf 3
    have := bound T sub f
    omega
  exact ⟨fin,by exact_mod_cast bound X Set.Subset.rfl fin⟩

end DimensionGrowth.SharpConic
