/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootOverlapIdeal

/-! The schematic image of the original Artin–Schreier cover on the
finite-root chart above spatial infinity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (R : Type) [CommRing R] [IsDomain R] (m : ℕ) (a : Fin (m+1))
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver (m+1) (S₀)
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "A₀" => Poly R (m+2)
local notation "z₀" => (X (Fin.succ (0:Fin (m+1))) : A₀)
local notation "u₀" => finiteRootSpatialChart R m a
local notation "U₀" => projectiveSpaceOver.standardChart 1 (P₀) 0
local notation "V₀" => ((W₀) ↘ (P₀)) ⁻¹ᵁ projectiveSpaceOver.standardChart (m+1) (S₀) 0
local notation "ι₀" => biprojectiveChart R (m+1) 0 0

theorem finiteRootSpatialMark :
    (Scheme.IdealSheafData.vanishingIdeal (V₀).compl).comap (u₀) = affineBoundaryIdeal (Ideal.span {z₀}) := by
  have raw := (biprojectiveMarkedHyperplanes R (m+1) a.succ 0 0 0).1
  have index : ((finSuccAboveEquiv a.succ) (0:Fin (m+1))).val = 0 := Fin.succ_succAbove_zero a
  rw [index] at raw
  rw [finiteRootSpatialChart,Scheme.IdealSheafData.comap_comp,raw,affineBoundaryIdeal_pull,Ideal.map_span,Set.image_singleton]
  exact congrArg (fun x : A₀ ↦ affineBoundaryIdeal (Ideal.span {x}))
    ((finiteRootFlatten_C R m (X 0)).trans (rename_X _ _))

theorem finiteRootSpatialChart_range : (u₀) ⁻¹ᵁ (ι₀).opensRange = PrimeSpectrum.basicOpen (z₀) := by
  have inside (x : Spec (.of (A₀))) : (u₀) x ∈ U₀ := by
    change (u₀) x ∈ ((U₀) : Set (W₀))
    rw [← projectiveSpaceOver.range_affineChart 1 0 (finSuccAboveEquiv 0) (P₀)]
    exact ⟨_,rfl⟩
  have support := congrArg (fun I : (Spec (.of (A₀))).IdealSheafData ↦ (I.support : Set (Spec (.of (A₀))))) (finiteRootSpatialMark R m a)
  rw [Scheme.IdealSheafData.support_comap,affineBoundaryIdeal_support,PrimeSpectrum.zeroLocus_span] at support
  rw [biprojectiveChart_range]
  ext x
  change (u₀) x ∈ (U₀) ∧ (u₀) x ∈ (V₀) ↔ _
  rw [and_iff_right (inside x)]
  change (u₀) x ∈ V₀ ↔ z₀ ∉ x.asIdeal
  have eq := Set.ext_iff.mp support x
  change ((u₀) x ∉ V₀) ↔ ({z₀} : Set (A₀)) ⊆ (x.asIdeal : Set (A₀)) at eq
  rw [Set.singleton_subset_iff] at eq
  simpa only [not_not, SetLike.mem_coe] using not_congr eq

variable [IsNoetherianRing R]
theorem finiteRootChartImageLocalized (F : Poly R (m+1)) (d q : ℕ) (deg : F.totalDegree ≤ d) :
    (phaseCoverImmersion R (m+1) (finiteRootUnivariate F q)).ker.comap (u₀) =
      affineBoundaryIdeal (localizedClosureIdeal (Ideal.span {finiteRootEquation a F d q}) (z₀)) := by
  let h := finiteRootUnivariate F q
  let f := finiteRootEquation a F d q
  let J := Ideal.span {f}
  have : QuasiCompact (phaseClosedEmbedding h ≫ (ι₀)) := quasiCompact_of_noetherianSpace_source _
  exact phaseChartImageIdeal (ι₀) (phaseClosedEmbedding h) (u₀) (z₀) _ (finiteRootSpatialChart_range R m a)
    (finiteRootOverlap_commute R m a) J (finiteRootOverlapIdeal F q a d deg)

theorem finiteRootChartImage (F : Poly R (m+1)) (d q : ℕ) (deg : F.totalDegree ≤ d)
    (noFactor : ¬ (z₀) ∣ finiteRootEquation a F d q) :
    (phaseCoverImmersion R (m+1) (finiteRootUnivariate F q)).ker.comap (u₀) =
      affineBoundaryIdeal (Ideal.span {finiteRootEquation a F d q}) := by
  exact (finiteRootChartImageLocalized R m a F d q deg).trans
    (congrArg affineBoundaryIdeal (finiteRootSingleBoundaryClosure (z₀) _ prime_X noFactor))

end DimensionGrowth.WeilDeformation
