/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalFibre
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree

/-! Codimension five for the critical opposite-scalar displacements
at transverse rank three. The normal parameter zero is admitted as a
separate fibre. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The parameters killing every radical direction form a linear
subspace in the original displacement variables. -/
theorem radicalCritical_subspace {F : Poly k n} (hom : F.IsHomogeneous 3) (A : Submodule k (Vec k n)) :
    ∃ D : Submodule k (Vec k n), ∀ p, p ∈ D ↔ ∀ a ∈ A, hessian F p *ᵥ a=0 := by
  let D := ⨅ a : A, (hessian F a.val).mulVecLin.ker
  refine ⟨D,fun p ↦ ?_⟩
  change p ∈ ⨅ a : A, (hessian F a.val).mulVecLin.ker ↔ _
  rw [Submodule.mem_iInf]
  exact ⟨fun h a ha ↦ (cubicHessian_mul_swap hom p a).trans (h ⟨a,ha⟩),
    fun h a ↦ (cubicHessian_mul_swap hom a.val p).trans (h a a.property)⟩

/-- Over the nonzero critical parameters at most dim A dimensions are
available in each fibre, and at most one parameter dimension remains.
Over zero the single fibre has dimension at most dim A+1. -/
theorem lowHessian_criticalTransverseCodim [IsAlgClosed k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 3) (span : finrank k S+3=n)
    (full : effective F=n) (large : 9≤n) :
    codimAtLeast {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2 ∧ ∀ a ∈ A, hessian F h *ᵥ a=0} 5 := by
  classical
  let Z := {h | h ∉ sectionVertex F H ∧ (hessian F h).rank ≤ 2 ∧ ∀ a ∈ A, hessian F h *ᵥ a=0}
  have inside (p : Vec k n) (hp : p ∈ Z) : p ∈ H ∧ p ∉ sectionVertex F H ∧ (hessian F p).rank ≤ 2 := by
    refine ⟨?_,hp.1,hp.2.1⟩
    by_contra off
    have lower := normalFlag_offHessian_rank hom flag p off
    have upper : (hessian F p).rank ≤ 2 := hp.2.1
    omega
  obtain ⟨_,_,_,_,_,_,_,rA⟩ := flag.2.2.2
  let V := Z ∩ (S : Set _)
  let W := Z ∩ (S : Set _)ᶜ
  have atZero := (lowHessian_normalFibre hom flag V (fun p hp ↦ inside p hp.1)
    (fun p hp q hq ↦ S.sub_mem hp.2 hq.2)).1
  obtain ⟨m,L,ker⟩ := coordinateQuotient_kernel S
  obtain ⟨bs,cs⟩ := linearKernel_constructible L
  rw [ker] at cs
  obtain ⟨_,complement⟩ := constructibleComplement_bound n bs
  obtain ⟨D,crit⟩ := radicalCritical_subspace hom A
  obtain ⟨_,C,cKer⟩ := coordinateQuotient_kernel D
  obtain ⟨_,cd⟩ := linearKernel_constructible C
  rw [cKer] at cd
  obtain ⟨_,ct⟩ := hessianRank_offSubspace_constructible F (sectionVertexSpace F H) 2
  have equal : Z = {h | h ∉ sectionVertexSpace F H ∧ (hessian F h).rank ≤ 2} ∩ (D : Set _) := by
    ext h
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ h ∈ D
    rw [crit]; tauto
  have cw : ∃ b, complexity W b := by
    rw [show W = Z ∩ (S : Set _)ᶜ from rfl,equal]
    exact ⟨_,(ct.inter cd).inter (complement k S cs)⟩
  have fibres := linearProjection_fibre_dimension W cw L (e := finrank k A) (fun w ↦
    lowHessian_criticalNormalFibre hom flag span full large {h ∈ W | L h=w}
      (fun h hh ↦ inside h hh.1.1)
      (fun h hh p hp ↦ by rw [←ker,LinearMap.mem_ker,map_sub,hh.2,hp.2,sub_self])
      (fun _ hh ↦ hh.1.2) (fun _ hh ↦ hh.1.1.2.2))
  obtain ⟨a,ha,rk⟩ := normalFlag_radical_rankTwo hom A (by omega)
  let M := (hessian F a).mulVecLin
  have im : L '' W ⊆ (M.ker.map L : Set (Vec k m)) := by
    rintro _ ⟨p,hp,rfl⟩
    exact Submodule.mem_map_of_mem (show p ∈ M.ker from (cubicHessian_mul_swap hom a p).trans (hp.1.2.2 a ha))
  have dimW := (affineDim_mono im).trans_eq (subspace_affineDim (M.ker.map L))
  have sk : S ≤ M.ker := normalFlag_radicalHessian hom flag ha
  have size := subspace_map_nullity L M.ker
  rw [ker,inf_eq_right.mpr sk] at size
  change finrank k (M.ker.map L) + finrank k S = finrank k M.ker at size
  have dimM := M.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,Matrix.finrank_range_mulVecLin] at dimM
  change (hessian F a).rank + finrank k M.ker = n at dimM
  have cap : finrank k (M.ker.map L) + finrank k A ≤ n-5 := by omega
  have dW : dimAtMost W (n-5 : ℕ) := dimAtMost_of_affineDim_le _ ((fibres.trans
    (add_le_add_left dimW _)).trans (by exact_mod_cast cap))
  have dV : dimAtMost V (n-5 : ℕ) := by
    have eq : finrank k A+1 = n-5 := by omega
    exact eq ▸ atZero
  have cover : Z ⊆ W ∪ V := fun p hp ↦ by
    by_cases hs : p ∈ S
    · exact Or.inr ⟨hp,hs⟩
    · exact Or.inl ⟨hp,hs⟩
  exact Or.inr ⟨by omega,(affineDim_mono cover).trans (affineDim_le_of_dimAtMost (dimAtMost_union dW dV))⟩

end DimensionGrowth
