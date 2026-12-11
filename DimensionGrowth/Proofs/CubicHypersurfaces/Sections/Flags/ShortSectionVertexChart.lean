/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FlatTripleSections

/-! Sections through an ambient vertex in the short-section counts in dimensions five through
seven. The incidence uses a nonzero vector in the geometric vertex, so its projection includes
subspaces whose intersection with the vertex has no chosen K-point. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

theorem sectionMeetingSubspace_chartCover (n s : ℕ) (hs : 2 ≤ s) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (V : Submodule k (Vec k n))
      (e : Fin 4 ⊕ Fin s ≃ Fin n), finrank k V ≤ s-1 →
      ∃ Y : Set (Vec k (4*s)), complexity Y b ∧ dimAtMost Y ((4*s-2:ℕ):ℤ) ∧
        ∀ W x, x ≠ 0 → x ∈ V → x ∈ chartSection e W → W ∈ Y := by
  classical
  let h := 4*s
  let first := Fin.castAdd n (n := h)
  let last := Fin.natAdd h (m := n)
  obtain ⟨c,cover⟩ := largeFibreCover h n ((h+n)+((n+1)+(s+2))+1) (h-2) 0
  refine ⟨h+n*c,?_⟩
  intro k _ _ V e rank
  obtain ⟨forms,len,linear,locus⟩ := subspace_boundedLinearEquations V
  let A (i : Fin n) : Chart k n := ⟨forms,[X i]⟩
  have mem (i) (x : Vec k n) : x ∈ (A i).carrier ↔ x ∈ V ∧ x i ≠ 0 := by
    rw [← SetLike.mem_coe, ← locus, zeroLocus_span]
    simp [A,Chart.carrier,MvPolynomial.aeval_eq_eval]
  have bound (i) : (A i).bounded (n+1) := by
    refine ⟨by simp [A]; omega,?_⟩
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact (linear f hf).totalDegree_le.trans (by omega)
    · obtain rfl := List.mem_singleton.mp hf; simp
  let D (i : Fin n) := ((A i).pullCoordinates last).meet (pointIncidenceChart e first last)
  have inc (i) (W : Vec k h) (x : Vec k n) :
      Fin.append W x ∈ (D i).carrier ↔ (x ∈ V ∧ x i ≠ 0) ∧ x ∈ chartSection e W := by
    simp only [D,Chart.meet_mem,Chart.pullCoordinates_mem,pointIncidenceChart_mem,last,first,
      Function.comp_def,Fin.append_left,Fin.append_right,mem]
  have cd (i) := Chart.bounded_meet (Chart.bounded_pullCoordinates (bound i) last) (pointIncidenceChart_bounded (k := k) e first last)
  have vd : dimAtMost (V : Set (Vec k n)) ((s-1:ℕ):ℤ) := Or.inr ⟨finrank k V,subspace_affineDim V,by exact_mod_cast rank⟩
  have dim (i) : dimAtMost (D i).carrier ((h-2+(0+1):ℕ):ℤ) := by
    rw [show h-2+(0+1) = (s-1)+(4*s-1*s) by dsimp only [h]; omega]
    apply incidence_dimension_over_tail _ ⟨_,Chart.complexity_carrier (cd i)⟩ _ vd
    · intro z hz
      have eq : Fin.append (z ∘ first) (z ∘ last) = z := Fin.append_castAdd_natAdd
      exact ((inc i _ _).mp (eq.symm ▸ hz)).1.1
    · intro x
      by_cases nz : x = 0
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun W hw ↦ ((inc i W x).mp hw).1.2 (congrFun nz i))
      let E := Matrix.of (fun _ : Fin 1 ↦ x)
      apply dimAtMost_subset _ (containingChart_geometry e E (linearIndependent_unique_iff.mpr nz)).2
      intro W hw
      exact (containingChart_iff_rows ..).mpr fun _ ↦ ((inc i W x).mp hw).2
  choose Y comp hd includes using fun i ↦ cover k (D i).carrier (Chart.complexity_carrier (cd i)) (dim i)
  refine ⟨⋃ i, Y i,complexity_iUnion_fin Y comp,dimAtMost_iUnion_fin Y hd,?_⟩
  intro W x nz hx onW
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! zero; exact nz (funext zero)
  apply Set.mem_iUnion.mpr
  refine ⟨i,includes i ?_⟩
  change ¬ dimAtMost {v | Fin.append W v ∈ (D i).carrier} 0
  apply puncturedLine_positiveDim _ x i hi
  intro t ht
  apply (inc i _ _).mpr
  rw [← chartSectionMap_range] at onW ⊢
  exact ⟨⟨V.smul_mem t hx,mul_ne_zero ht hi⟩,Submodule.smul_mem _ t onW⟩

end DimensionGrowth
