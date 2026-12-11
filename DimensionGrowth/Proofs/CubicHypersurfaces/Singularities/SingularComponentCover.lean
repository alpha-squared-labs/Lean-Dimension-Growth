/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.LinearSections
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A uniform degree budget for the singular locus of a cubic fourfold.
The degrees of components of every dimension enter the same budget. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- A positive-rank linear subspace in a finite union of projective
closed sets is contained in one member. The cover is allowed to omit
the zero vector. -/
theorem subspace_in_finite_cover [Infinite k] {n d : ℕ} (U : Submodule k (Vec k n)) (rank : finrank k U = d+1)
    {ι : Type*} [Fintype ι] (P : ι → Ideal (Poly k n))
    (cover : ∀ x ∈ U, x ≠ 0 → ∃ i, x ∈ zeroLocus k (P i)) :
    ∃ i, P i ≤ vanishingIdeal k (U : Set (Vec k n)) := by
  classical
  let I : Ideal (Poly k n) := vanishingIdeal k (U : Set (Vec k n))
  have good : IsProjectiveIdeal I := (subspaceIdeal_dimension U rank).1
  by_contra! none
  choose g hg ng using fun i ↦ not_le_iff_exists_mem_notMem.mp (none i)
  obtain ⟨j, nj⟩ := good.2.2
  have product : X j * (∏ i, g i) ∈ I := by
    intro x hx
    change eval x (X j * ∏ i, g i) = 0
    rcases eq_or_ne x 0 with rfl | nx
    · simp
    obtain ⟨i, hi⟩ := cover x hx nx
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (show eval x (g i) = 0 from hi _ (hg i)), mul_zero]
  have mem := (good.2.1.mem_or_mem product).resolve_left nj
  obtain ⟨i, _, hi⟩ := good.2.1.prod_mem_iff.mp mem
  exact ng i hi

/-- Cutting successively by the six first partials costs at most
3·2⁶ in total reduced projective degree. Under the singular dimension
hypothesis every piece has projective dimension at most two. -/
theorem cubicFourfold_singularDegreeCover [IsAlgClosed k] {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (sing : dimAtMost (singularCone F) 3) :
    ∃ l : List (Ideal (Poly k 6) × ℕ × ℕ), (l.map (fun t ↦ t.2.2)).sum ≤ 192 ∧
      (∀ t ∈ l, IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2 ∧ t.2.1 ≤ 2) ∧
      ∀ x ∈ singularCone F, x ≠ 0 → ∃ t ∈ l, x ∈ zeroLocus k t.1 := by
  let I := Ideal.span {F}
  let derivatives := List.ofFn (fun i ↦ pderiv i F)
  let J := I ⊔ Ideal.span {g | g ∈ derivatives}
  have initial := prime_degreeCover I (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) (by decide)
  have cover : projectiveDegreeCover J 192 := by
    have all (g) (hg : g ∈ derivatives) : g.IsHomogeneous 2 := by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
      exact hom.pderiv
    simpa only [derivatives, List.length_ofFn, Nat.reducePow, Nat.reduceMul] using
      initial.formSections derivatives all (by decide)
  have eq : zeroLocus k J = singularCone F := by
    ext x
    change x ∈ zeroLocus k (Ideal.span {F} ⊔ Ideal.span {g | g ∈ derivatives}) ↔ _
    rw [← Ideal.span_union, zeroLocus_span]
    simp only [Set.forall_mem_union, Set.forall_mem_singleton, Set.mem_ofPred_eq, derivatives,
      List.forall_mem_ofFn_iff, MvPolynomial.aeval_eq_eval]
    rfl
  obtain ⟨l, total, good, covers⟩ := cover
  refine ⟨l, total, ?_, fun x hx nx ↦ (covers x nx).mp (eq.ge hx)⟩
  intro t ht
  obtain ⟨le, proj, pos, deg⟩ := good t ht
  have dim := (affineDim_mono ((zeroLocus_anti_mono (K := k) le).trans eq.le)).trans
    (affineDim_le_of_dimAtMost (d := 3) sing)
  rw [affineDim, vanishingIdeal_zeroLocus_eq_radical, proj.2.1.radical,
    coneDimension_of_dimDegree _ proj deg] at dim
  have d : t.2.1+1 ≤ 3 := by exact_mod_cast dim
  exact ⟨proj, pos, deg, by omega⟩

end DimensionGrowth
