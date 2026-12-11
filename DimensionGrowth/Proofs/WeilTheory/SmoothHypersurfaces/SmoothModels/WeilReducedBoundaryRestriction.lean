/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilCompactificationBoundary
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

/-! Restriction of the canonical reduced components in the compactification
to an open chart, with their full scheme structures. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V T : Scheme.{0}} (u : V ⟶ T) [IsOpenImmersion u] (U : T.Opens)

private abbrev boundaryChartMap : ↥((u ⁻¹ᵁ U).compl : Set V) → ↥(U.compl : Set T) :=
  (U.compl : Set T).restrictPreimage u

private theorem boundaryChartEmbedding : Topology.IsOpenEmbedding (boundaryChartMap u U) :=
  u.isOpenEmbedding.restrictPreimage (U.compl : Set T)

private def boundaryChartComponent (i : boundaryIndex U)
    (meets : (i.val ∩ Set.range (boundaryChartMap u U)).Nonempty) : boundaryIndex (u ⁻¹ᵁ U) :=
  ⟨(boundaryChartMap u U) ⁻¹' i.val,
    preimage_mem_irreducibleComponents i.property (boundaryChartEmbedding u U) meets⟩

private theorem boundaryChartComponent_ideal (i : boundaryIndex U)
    (meets : (i.val ∩ Set.range (boundaryChartMap u U)).Nonempty) :
    (reducedBoundaryComponent U i).comap u =
      reducedBoundaryComponent (u ⁻¹ᵁ U) (boundaryChartComponent u U i meets) := by
  apply Scheme.IdealSheafData.comap_vanishingIdeal_of_etale
  ext x
  change (∃ y : ↥((u ⁻¹ᵁ U).compl : Set V), boundaryChartMap u U y ∈ i.val ∧ y.val = x) ↔
    ∃ z : ↥(U.compl : Set T), z ∈ i.val ∧ z.val = u x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨boundaryChartMap u U y,hy,rfl⟩
  · rintro ⟨z,hz,eq⟩
    have hx : u x ∉ U := eq ▸ z.property
    let y : ↥((u ⁻¹ᵁ U).compl : Set V) := ⟨x,hx⟩
    have same : boundaryChartMap u U y = z := Subtype.ext eq.symm
    exact ⟨y,same ▸ hz,rfl⟩

/-- On any open chart a global reduced component either misses the chart
or restricts scheme-theoretically to one of its actual reduced components. -/
theorem reducedBoundaryComponent_on_open (i : boundaryIndex U) :
    (reducedBoundaryComponent U i).comap u = ⊤ ∨
      ∃ j : boundaryIndex (u ⁻¹ᵁ U), (reducedBoundaryComponent U i).comap u =
        reducedBoundaryComponent (u ⁻¹ᵁ U) j := by
  by_cases meets : (i.val ∩ Set.range (boundaryChartMap u U)).Nonempty
  · exact Or.inr ⟨_, boundaryChartComponent_ideal u U i meets⟩
  · left
    rw [← Scheme.IdealSheafData.vanishingIdeal_bot]
    apply Scheme.IdealSheafData.comap_vanishingIdeal_of_etale
    ext x
    change False ↔ ∃ z : ↥(U.compl : Set T), z ∈ i.val ∧ z.val = u x
    constructor
    · exact False.elim
    · rintro ⟨z,hz,eq⟩
      have hx : u x ∉ U := eq ▸ z.property
      let y : ↥((u ⁻¹ᵁ U).compl : Set V) := ⟨x,hx⟩
      exact meets ⟨z,hz,y,Subtype.ext eq.symm⟩

/-- Every irreducible boundary component found on an open chart comes
from a global component, with its reduced ideal preserved. -/
theorem reducedBoundaryComponent_lifts_from_open (j : boundaryIndex (u ⁻¹ᵁ U)) :
    ∃ i : boundaryIndex U, (reducedBoundaryComponent U i).comap u =
      reducedBoundaryComponent (u ⁻¹ᵁ U) j := by
  let r := boundaryChartMap u U
  have emb := boundaryChartEmbedding u U
  obtain ⟨I,hI,sub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (r '' j.val) (j.property.1.image r emb.continuous.continuousOn)
  let i : boundaryIndex U := ⟨I,hI⟩
  obtain ⟨x,hx⟩ := j.property.1.nonempty
  have meets : (i.val ∩ Set.range r).Nonempty := ⟨r x,sub ⟨x,hx,rfl⟩,x,rfl⟩
  let j' := boundaryChartComponent u U i meets
  have le : j.val ⊆ j'.val := fun x hx ↦ sub ⟨x,hx,rfl⟩
  have same : j' = j := Subtype.ext (Set.Subset.antisymm (j.property.2 j'.property.1 le) le)
  exact ⟨i, (boundaryChartComponent_ideal u U i meets).trans
    (congrArg (reducedBoundaryComponent (u ⁻¹ᵁ U)) same)⟩

end DimensionGrowth.WeilDeformation
