/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotLoci

/-! The simultaneous zero and first-unit strata as locally closed subschemes of the affine
parameter and free-coordinate charts. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {m f : ℕ} (D : Chart K m) (v : Fin f → Poly K m)

/-- The closed inclusion of the incidence chart in the original affine chart. -/
abbrev affineIncidenceInclusion : affineFreeChart (incidenceChart D v) f ⟶ affineFreeChart D f :=
  affineClosedPivot D f (List.ofFn v)

theorem affineIncidence_locus (x : affineFreeChart D f) :
    x ∈ Set.range (affineIncidenceInclusion D v) ↔ ∀ i, x ∉ affinePivotOpen D f (v i) := by
  change x ∈ Set.range (affineClosedPivot D f (List.ofFn v)) ↔ _
  simpa only [List.forall_mem_ofFn_iff] using affineClosedPivot_locus D f (List.ofFn v) x

def earlierSlopes (i : Fin f) := List.ofFn (fun b : Fin i.val ↦ v ⟨b.val,b.isLt.trans i.isLt⟩)

variable (i : Fin f)
local notation "L" => earlierSlopes v i
local notation "P" => chartAppendEquations D (L)
local notation "c" => affineClosedPivot D f (L)
local notation "O" => affinePivotOpen D f (v i)
local notation "OP" => affinePivotOpen (P) f (v i)
local notation "u" => affineOpenPivot (P) f (v i)

theorem affinePrior_locus (x : affineFreeChart D f) :
    x ∈ Set.range (c) ↔ ∀ b < i, x ∉ affinePivotOpen D f (v b) := by
  rw [affineClosedPivot_locus]
  simp only [earlierSlopes,List.forall_mem_ofFn_iff]
  exact ⟨fun h b hb ↦ h ⟨b.val,hb⟩,fun h b ↦ h _ b.isLt⟩

theorem affinePrior_pivotPreimage : (c) ⁻¹ᵁ (O) = (OP) := by
  ext x
  change MvPolynomial.map (σ := Fin f) (chartClosedMap D (L)) (MvPolynomial.C (chartMap D (v i))) ∉ x.asIdeal ↔ _
  rw [MvPolynomial.map_C,chartClosedMap_apply]
  rfl

/-- The unit chart is isomorphic over the preceding closed scheme to the
inverse image of the next principal open. -/
def affineUnitStratumIso : affineFreeChart (unitChart D v i) f ≅ ((c) ⁻¹ᵁ (O)).toScheme := by
  letI := (affineOpenPivot_geometry (P) f (v i)).1
  apply IsOpenImmersion.isoOfRangeEq (u) ((c) ⁻¹ᵁ (O)).ι
  rw [Scheme.Opens.range_ι,affinePrior_pivotPreimage, (affineOpenPivot_geometry (P) f (v i)).2]

theorem affineUnitStratumIso_fac : (affineUnitStratumIso D v i).hom ≫ ((c) ⁻¹ᵁ (O)).ι = (u) := by
  let := (affineOpenPivot_geometry (P) f (v i)).1
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

end DimensionGrowth.EndpointOrthogonality
