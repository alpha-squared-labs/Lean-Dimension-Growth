/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryEndpointStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The one- and two-dimensional strata on the open six-output
incidence. `Claim.topDegreeTwists` adds two independent joint conditions on the latter. -/
public noncomputable section
namespace DimensionGrowth

theorem sixTernary_openStrata_codimension {k : Type} [Field k] [IsAlgClosed k] (M : NormalForms k 3 6) :
    codimAtLeast (twoEndpointStratum M 1) 2 ∧ codimAtLeast (twoEndpointStratum M 2) 5 := by
  constructor
  · refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=7) (dimAtMost_subset ?_ (ternaryEndpoints_positiveFibres_dimension M))⟩
    exact fun _ h ↦ h.2.ge
  · apply codim_subset _ (sixTernary_twoEndpoint_codimension M) le_rfl
    exact fun _ h ↦ h.2.ge

/-- Intersect `Claim.topDegreeTwists`'s exceptional frequencies with the actual
dimension-two base in the nine plus nine parameters. -/
theorem sixTernary_openTopSupport (b : ℕ) : ∃ d,
    ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 3 6) (V : Vec k 9 → Set (Vec k 9)),
      complexity (joint V) b →
      (∀ z, affineDim (twoEndpointFiber M (front (n:=6) z) (back (m:=3) z))=2 → codimAtLeast (V z) 2) →
      let W := joint V ∩ (front (n:=9) ⁻¹' twoEndpointStratum M 2)
      complexity W d ∧ codimAtLeast W 7 := by
  obtain ⟨a,sz⟩ := twoEndpointStratum_complexity 3 6 2
  refine ⟨b+(18+a)+b*(18+a),?_⟩
  intro k _ _ M V size dim W
  let L := LinearMap.funLeft k k (Fin.castAdd 9 : Fin 9 → Fin 18)
  have cx : complexity W _ := size.inter (complexity_linearPullback L (sz k M))
  refine ⟨cx,Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=11) ?_⟩⟩
  apply segreJointCut (a:=4) (d:=7) V size (twoEndpointStratum M 2) (twoEndpointStratum M 2)
    (sz k M) (segreDim_of_codim (sixTernary_openStrata_codimension M).2)
    (fun _ _ hz ↦ hz) (fun z _ hz ↦ segreDim_of_codim (dim z hz.2))

end DimensionGrowth
