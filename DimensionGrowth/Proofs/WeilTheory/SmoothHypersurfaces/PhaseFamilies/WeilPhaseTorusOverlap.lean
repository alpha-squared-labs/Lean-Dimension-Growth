/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilModifiedPhaseChartImage

/-! Overlap of the genuine finite phase chart with the resolved
double-infinity chart is the principal coordinate torus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem openFromPrincipalBoundary {A : Type} [CommRing A] {Y : Scheme.{0}} (u : Spec (.of A) ⟶ Y)
    (U : Y.Opens) (x : A) (mark : (Scheme.IdealSheafData.vanishingIdeal U.compl).comap u =
      affineBoundaryIdeal (Ideal.span {x})) : u ⁻¹ᵁ U = PrimeSpectrum.basicOpen x := by
  have eq := congrArg (fun I : (Spec (.of A)).IdealSheafData ↦ (I.support : Set (Spec (.of A)))) mark
  rw [Scheme.IdealSheafData.support_comap,affineBoundaryIdeal_support,PrimeSpectrum.zeroLocus_span] at eq
  apply SetLike.ext'
  change ((u ⁻¹ᵁ U).carrier) = (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum A))
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact (compl_compl ((u ⁻¹ᵁ U).carrier)).symm.trans (congrArg (fun t : Set (PrimeSpectrum A) ↦ tᶜ) eq)

variable (R : Type) [CommRing R] [IsDomain R] (m : ℕ) (s : Fin (m+1)) (i : Fin (m+2)) (j : Fin 2)
local notation "B₀" => Poly R m
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver (m+1) (S₀)
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "u₀" => phasePlaneChart R m s i j
local notation "A₂" => Poly (B₀) 2

theorem phasePlaneTorusOverlap (spaceInfinity : ((finSuccAboveEquiv i) s).val = 0)
    (rootInfinity : ((finSuccAboveEquiv j) (0 : Fin 1)).val = 0) :
    (u₀) ⁻¹ᵁ (biprojectiveChart R (m+1) 0 0).opensRange = planeTorus (A := B₀) := by
  let U := projectiveSpaceOver.standardChart 1 (P₀) 0
  let V := ((W₀) ↘ (P₀)) ⁻¹ᵁ projectiveSpaceOver.standardChart (m+1) (S₀) 0
  obtain ⟨h₀,h₁⟩ := phasePlaneChart_marks R m s i j spaceInfinity rootInfinity
  rw [biprojectiveChart_range]
  change (u₀) ⁻¹ᵁ U ⊓ (u₀) ⁻¹ᵁ V = _
  rw [openFromPrincipalBoundary (u₀) U (X 1) h₁,openFromPrincipalBoundary (u₀) V (X 0) h₀,inf_comm]
  exact (PrimeSpectrum.basicOpen_mul ..).symm

/-- On every toric chart above a fixed plane chart at double infinity
the actual lifted finite phase chart pulls back to D(zw), independently
of the number of blowup steps. -/
theorem phaseResolvedTorusOverlap (d q : ℕ) (spaceInfinity : ((finSuccAboveEquiv i) s).val = 0)
    (rootInfinity : ((finSuccAboveEquiv j) (0 : Fin 1)).val = 0)
    {v : A₂ →ₐ[B₀] A₂} (path : EuclideanPath (B₀) d q v)
    (h : Spec (.of (A₂)) ⟶ (phaseModifiedAmbient R (m+1) d q).left)
    (chart : h ≫ (phaseModifiedAmbient R (m+1) d q).hom = planeMap (B₀) v ≫ (u₀)) :
    h ⁻¹ᵁ (modifiedFinitePhaseChart R (m+1) d q).opensRange = planeTorus (A := B₀) := by
  rw [modifiedFinitePhaseChart_range, ← Scheme.Hom.comp_preimage, chart, Scheme.Hom.comp_preimage,
    phasePlaneTorusOverlap R m s i j spaceInfinity rootInfinity, euclideanPath_torus path]

end DimensionGrowth.WeilDeformation
