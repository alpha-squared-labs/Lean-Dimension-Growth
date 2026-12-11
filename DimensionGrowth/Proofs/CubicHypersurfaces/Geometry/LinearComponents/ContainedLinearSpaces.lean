/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The Fano incidences for linear components of fourfold sections.
Fixing a direction outside the vertex gives a proper quadratic cut.
Every contained three-space through that direction consumes one of
at most six components of the cut. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {n : ℕ}

/-- A polynomial vanishing along a subspace has vanishing first polar
there in each direction of the subspace. -/
theorem polar_vanishes_on_subspace {F : Poly k n} {U : Submodule k (Vec k n)}
    (van : ∀ x ∈ U, eval x F = 0) {w : Vec k n} (hw : w ∈ U) :
    ∀ x ∈ U, eval x (polar F w) = 0 := by
  obtain ⟨L, _, _, span, _⟩ := spanCoordinates (U : Set (Vec k n))
  have range := span.trans (Submodule.span_eq U)
  obtain ⟨v, rfl⟩ := (show w ∈ LinearMap.range L from range.ge hw)
  have zero : linearPullback L F = 0 := MvPolynomial.funext fun y ↦
    (eval_linearPullback L y F).trans ((van _ (range.le (LinearMap.mem_range_self L y))).trans (map_zero _).symm)
  intro x hx
  obtain ⟨y, rfl⟩ := (show x ∈ LinearMap.range L from range.ge hx)
  rw [← eval_linearPullback, ← polar_linearPullback, zero]
  simp [polar]

/-- For two contained linear spaces spanning the ambient vector space,
their entire intersection belongs to the original singular locus. -/
theorem containedSpaces_intersection_singular {F : Poly k n} (U V : Submodule k (Vec k n))
    (hu : ∀ x ∈ U, eval x F = 0) (hv : ∀ x ∈ V, eval x F = 0) (span : U ⊔ V = ⊤) :
    ((U ⊓ V : Submodule k (Vec k n)) : Set _) ⊆ singularCone F := by
  intro x hx
  refine ⟨hu _ hx.1, fun i ↦ ?_⟩
  have mem : (Pi.single i (1:k) : Vec k n) ∈ U ⊔ V := span ▸ Submodule.mem_top
  obtain ⟨u, hy, v, hz, eq⟩ := Submodule.mem_sup.mp mem
  have uval := polar_vanishes_on_subspace hu hy x hx.1
  have vval := polar_vanishes_on_subspace hv hz x hx.2
  have add : eval x (polar F (u+v)) = 0 := by
    simpa only [polar, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, uval, vval, add_zero] using
      (show eval x (polar F u) + eval x (polar F v) = 0 by rw [uval,vval,add_zero])
  rw [eq] at add
  simpa [polar, Pi.single_apply, ite_smul] using add

/-- In four variables a nonzero cubic has at most three distinct
projective plane components, including when the cubic is nonreduced. -/
theorem containedHyperplanes_count {d δ : ℕ} {F : Poly k (d+2)} (hom : F.IsHomogeneous δ)
    (nz : F ≠ 0) (pos : 0 < δ) :
    let S := {U : Submodule k (Vec k (d+2)) | finrank k U = d+1 ∧ ∀ x ∈ U, eval x F = 0}
    S.Finite ∧ S.ncard ≤ δ := by
  have degree := hypersurface_dimDegree hom nz pos
  have test (U : Submodule k (Vec k (d+2))) :
      F ∈ vanishingIdeal k (U : Set (Vec k (d+2))) ↔ ∀ x ∈ U, eval x F = 0 := Iff.rfl
  simpa only [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, test] using linearComponents_count (Ideal.span {F}) degree

/-- Each contained linear space of codimension two in the ambient
projective space through a nonvertex direction is a component of the
cubic-polar intersection. -/
theorem cubicLinearSpaces_through_nonvertex {d : ℕ} {F : Poly k (d+3)} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (w : Vec k (d+3)) (nw : polar F w ≠ 0) :
    let S := {U : Submodule k (Vec k (d+3)) | finrank k U = d+1 ∧ w ∈ U ∧ ∀ x ∈ U, eval x F = 0}
    S.Finite ∧ S.ncard ≤ 6 := by
  let I := Ideal.span {F}
  let Q := polar F w
  have quad : Q.IsHomogeneous 2 := cubicPolar_homogeneous hom w
  have proper : Q ∉ I := by
    intro mem
    have h := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nw
    rw [hom.totalDegree irr.ne_zero, quad.totalDegree nw] at h
    omega
  have degree := section_dimDegree (d := d) I (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) quad proper (by decide)
  obtain ⟨fin, count⟩ := linearComponents_count (I ⊔ Ideal.span {Q}) degree
  let S := {U : Submodule k (Vec k (d+3)) | finrank k U = d+1 ∧ w ∈ U ∧ ∀ x ∈ U, eval x F = 0}
  have sub : S ⊆ {U : Submodule k (Vec k (d+3)) | finrank k U = d+1 ∧
      I ⊔ Ideal.span {Q} ≤ vanishingIdeal k (U : Set (Vec k (d+3)))} := by
    rintro U ⟨rank, mem, van⟩
    exact ⟨rank, sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr van))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (polar_vanishes_on_subspace van mem)))⟩
  exact ⟨fin.subset sub, (Set.ncard_le_ncard sub fin).trans count⟩

/-- Geometric three-spaces on an integral cubic fourfold through one
fixed nonvertex direction. -/
theorem containedThreeSpaces_through_nonvertex {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (w : Vec k 6) (nw : polar F w ≠ 0) :
    let S := {U : Submodule k (Vec k 6) | finrank k U = 4 ∧ w ∈ U ∧ ∀ x ∈ U, eval x F = 0}
    S.Finite ∧ S.ncard ≤ 6 :=
  cubicLinearSpaces_through_nonvertex (d := 3) hom irr w nw

omit [Infinite k] in
theorem exists_nonvertex_in_subspace {F : Poly k n} (W : Submodule k (Vec k n))
    (rank : n < effective F + finrank k W) : ∃ w ∈ W, polar F w ≠ 0 := by
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have dim : effective F + finrank k (LinearMap.ker D) = n := (vertex_kernel_rank F).2
  by_contra! all
  have le : W ≤ LinearMap.ker D := fun w hw ↦ (show w ∈ vertex F from all w hw)
  exact rank.not_ge ((Nat.add_le_add_left (Submodule.finrank_mono le) (effective F)).trans_eq dim)

/-- Any fixed projective line contains a nonvertex direction when the
ambient cubic has at least five effective variables. -/
theorem containedThreeSpaces_through_line {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (effectiveRank : 5 ≤ effective F)
    (W : Submodule k (Vec k 6)) (dim : 2 ≤ finrank k W) :
    let S := {U : Submodule k (Vec k 6) | finrank k U = 4 ∧ W ≤ U ∧ ∀ x ∈ U, eval x F = 0}
    S.Finite ∧ S.ncard ≤ 6 := by
  obtain ⟨w, mem, nz⟩ := exists_nonvertex_in_subspace (F := F) W (by omega)
  obtain ⟨finite, bound⟩ := containedThreeSpaces_through_nonvertex hom irr w nz
  have sub : {U : Submodule k (Vec k 6) | finrank k U = 4 ∧ W ≤ U ∧ ∀ x ∈ U, eval x F = 0} ⊆
      {U : Submodule k (Vec k 6) | finrank k U = 4 ∧ w ∈ U ∧ ∀ x ∈ U, eval x F = 0} :=
    fun U h ↦ ⟨h.1, h.2.1 mem, h.2.2⟩
  exact ⟨finite.subset sub, (Set.ncard_le_ncard sub finite).trans bound⟩

end DimensionGrowth
