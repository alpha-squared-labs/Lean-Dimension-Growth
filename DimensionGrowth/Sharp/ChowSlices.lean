/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowIncidence
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}

theorem finiteDimCover {S : Set (Vec k n)} {d : ℕ} {I : Set ι} (fin : I.Finite)
    (T : I → Set (Vec k n)) (dim : ∀ i, dimAtMost (T i) d)
    (sub : ∀ z ∈ S, ∃ i, z ∈ T i) : dimAtMost S d := by
  letI := fin.fintype
  let e := Fintype.equivFin I
  refine dimAtMost_subset ?_ (dimAtMost_iUnion_fin (fun j ↦ T (e.symm j)) (fun _ ↦ dim _))
  intro z hz
  obtain ⟨i,h⟩ := sub z hz
  exact Set.mem_iUnion.mpr ⟨e i,by simpa⟩

theorem sliceDim (e : Fin (r+1) ≃ ConicTestGrid) (sp : Sparse F P) (x : Vec k 4) :
    dimAtMost {u | Fin.append u x ∈ diagram F P e} (1:ℕ) := by
  by_cases nz : eval x P = 0
  · exact Or.inl (by ext u; simp [Incident,nz])
  let I := atPoint F x
  choose C eq using (fun i : I ↦ i.property.1.1)
  let T (i : I) := Submodule.span k {(C i).grid e}
  apply finiteDimCover (d:=1) (sp.through x nz).1 (fun i ↦ (T i : Set _))
  · intro i
    refine Or.inr ⟨1,?_,le_rfl⟩
    rw [subspace_affineDim,finrank_span_singleton ((C i).gridNZ e)]
  intro u hu
  obtain ⟨_,D,hx,on,c,_,rfl⟩ := (diagram_append u x).mp hu
  let i : I := ⟨D.pts,⟨⟨D,rfl⟩,on⟩,hx⟩
  obtain ⟨b,_,prop⟩ := D.gridProportional (C i) e (eq i).symm
  refine ⟨i,Submodule.mem_span_singleton.mpr ⟨c*b,?_⟩⟩
  rw [prop,smul_smul]

theorem diagramDim (e : Fin (r+1) ≃ ConicTestGrid) (nz : F ≠ 0) (sp : Sparse F P)
    (c : ∃ b, complexity (diagram F P e) b) :
    dimAtMost (diagram F P e) (4:ℕ) := by
  refine incidence_dimension_over_tail _ c _ (hypersurface_dimAtMost (d:=3) nz) ?_ (sliceDim e sp)
  rintro z ⟨_,C,hx,on,_⟩
  exact on _ hx

theorem bigSlice {u : Vec k (r+1)} {x : Vec k 4} (h : Incident F P e u x) :
    u ∈ largeFibreLocus (diagram F P e) 1 := by
  obtain ⟨nz,C,hx,on,c⟩ := h
  intro small
  have sub : {z | z ∈ C.pts ∧ eval z P ≠ 0} ⊆ {z | Fin.append u z ∈ diagram F P e} := by
    rintro z ⟨hz,hit⟩
    exact (diagram_append _ _).mpr ⟨hit,C,hz,on,c⟩
  have le := affineDim_le_of_dimAtMost (d:=1) (dimAtMost_subset sub small)
  rw [C.openDim hx nz] at le
  norm_num at le

end DimensionGrowth.SharpTest

