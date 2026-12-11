/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! At least two independent radical polars give an extra condition on
low-rank displacements. Where a fixed rank-two polar acts nontrivially,
the tangential fibre is smaller. Its critical normal parameters lie in
dimension at most one. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] {n R : ℕ}

/-- With at least two active radical directions the codimension is at
least R+1. This supplies codimension five at transverse rank four in
every vertex-free model with at least nine effective variables. -/
theorem lowHessian_activeTransverseCodim [IsAlgClosed k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (rank : 3 ≤ R) (span : finrank k S+3=n) (active : n+2 ≤ effective F+finrank k A) :
    codimAtLeast {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2} (R+1) := by
  let Z := {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2}
  obtain ⟨a,ha,rankTwo⟩ := normalFlag_radical_rankTwo hom A active
  let D := (hessian F a).mulVecLin
  have incl := flag.2.1
  have height := flag.2.2.1
  obtain ⟨_,_,_,_,_,_,_,transverse⟩ := flag.2.2.2
  have inside (h : Vec k n) (hz : h ∈ Z) : h ∈ H := by
    by_contra off
    have cap := normalFlag_offHessian_rank hom flag h off
    have : (hessian F h).rank ≤ 2 := hz.2
    omega
  obtain ⟨m,L,ker⟩ := coordinateQuotient_kernel S
  have fibre (T : Set (Vec k n)) (sub : T ⊆ Z) (w : Vec k m) :=
    lowHessian_normalFibre hom flag {h ∈ T | L h=w}
      (fun h hh ↦ ⟨inside h (sub hh.1),sub hh.1⟩)
      (fun h hh p hp ↦ by rw [← ker,LinearMap.mem_ker,map_sub,hh.2,hp.2,sub_self])
  obtain ⟨bz,cz⟩ := hessianRank_offSubspace_constructible F (sectionVertexSpace F H) 2
  change complexity Z bz at cz
  obtain ⟨bk,ck⟩ := linearKernel_constructible D
  obtain ⟨_,compl⟩ := constructibleComplement_bound n bk
  let C := Z ∩ (D.ker : Set (Vec k n))
  let U := Z ∩ (D.ker : Set (Vec k n))ᶜ
  have cu : ∃ b, complexity U b := ⟨_,cz.inter (compl k _ ck)⟩
  have cc : ∃ b, complexity C b := ⟨_,cz.inter ck⟩
  have dimU := linearProjection_fibre_dimension U cu L (fun w ↦
    (fibre U Set.inter_subset_left w).2 fun p hp ↦
      ⟨a,ha,fun e ↦ hp.1.2 ((cubicHessian_mul_swap hom a p).trans e)⟩)
  have dimC := linearProjection_fibre_dimension C cc L (fun w ↦ (fibre C Set.inter_subset_left w).1)
  have imU : L '' U ⊆ (H.map L : Set (Vec k m)) := by
    rintro _ ⟨h,hu,rfl⟩
    exact Submodule.mem_map_of_mem (inside h hu.1)
  have imC : L '' C ⊆ (D.ker.map L : Set (Vec k m)) := by
    rintro _ ⟨h,hc,rfl⟩
    exact Submodule.mem_map_of_mem hc.2
  have dimHU := (affineDim_mono imU).trans_eq (subspace_affineDim (H.map L))
  have dimKC := (affineDim_mono imC).trans_eq (subspace_affineDim (D.ker.map L))
  have sk : S ≤ D.ker := normalFlag_radicalHessian hom flag ha
  have sizeH := subspace_map_nullity L H
  have sizeK := subspace_map_nullity L D.ker
  rw [ker,inf_eq_right.mpr incl] at sizeH
  rw [ker,inf_eq_right.mpr sk] at sizeK
  have rankD := D.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,Matrix.finrank_range_mulVecLin] at rankD
  change (hessian F a).rank + finrank k D.ker = n at rankD
  have criticalSize : finrank k (D.ker.map L) + finrank k S + 2 ≤ n := by
    rw [sizeK,add_comm]
    exact (Nat.add_le_add_right rankTwo _).trans_eq rankD
  have u : dimAtMost U (n-(R+1) : ℕ) := dimAtMost_of_affineDim_le _
    ((dimU.trans (add_le_add_left dimHU _)).trans (by
      exact_mod_cast (show finrank k (H.map L) + finrank k A ≤ n-(R+1) by omega)))
  have c : dimAtMost C (n-(R+1) : ℕ) := dimAtMost_of_affineDim_le _
    ((dimC.trans (add_le_add_left dimKC _)).trans (by
      exact_mod_cast (show finrank k (D.ker.map L) + (finrank k A+1) ≤ n-(R+1) by omega)))
  have cover : Z ⊆ U ∪ C := fun x hx ↦ by
    by_cases hk : x ∈ D.ker
    · exact Or.inr ⟨hx,hk⟩
    · exact Or.inl ⟨hx,hk⟩
  exact Or.inr ⟨by omega,(affineDim_mono cover).trans (affineDim_le_of_dimAtMost (dimAtMost_union u c))⟩

end DimensionGrowth
