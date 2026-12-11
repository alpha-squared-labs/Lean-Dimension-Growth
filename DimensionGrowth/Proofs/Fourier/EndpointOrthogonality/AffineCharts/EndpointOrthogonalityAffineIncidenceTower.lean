/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotPhase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotCompactification
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceSheafTower

/-! The restriction of the original integral coefficient diagram to the
incidence chart in its own coordinates, including all precision maps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {K : Type} [Field K] {e f : ℕ} (D : Chart K e) (v : Fin f → Poly K e)
local notation "Z" => incidenceChart D v
local notation "cZ" => affineIncidenceInclusion D v

/-- The incidence closure is proper over the base of the original chart. -/
def affineIncidenceCompactification (C : TauCeti.Compactification (affineChartStructuralMap D f)) :
    TauCeti.Compactification (affineChartStructuralMap (Z) f) := by
  let h := (cZ) ≫ C.j
  apply TauCeti.Compactification.ofHom h.toImage (h.imageι ≫ C.p)
  rw [←Category.assoc,h.toImage_imageι]
  change ((cZ) ≫ C.j) ≫ C.p = _
  rw [Category.assoc,C.obj.ι_π]
  unfold affineIncidenceInclusion affineClosedPivot affineChartStructuralMap
  simp only [←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change MvPolynomial.map (σ := Fin f) (chartClosedMap D (List.ofFn v)) (MvPolynomial.C (chartMap D (MvPolynomial.C x))) =
    MvPolynomial.C (chartMap (Z) (MvPolynomial.C x))
  rw [MvPolynomial.map_C,chartClosedMap_apply]
  rfl

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)]
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "cZ" => affineIncidenceInclusion D (E.freeCoefficientPolynomial h l)
local notation "phase" A:arg => MvPolynomial.map (chartMap A) (E.freeVariablePolynomial h l)
local notation "T" A:arg => fourierIntegralLevelDiagram (k := k) (phase A)
local notation "M" => ModuleCat.{0} (Integral k)

/-- The precision maps on the restricted sheaves are epimorphic. Finite
compatible coordinates for regular stalks identify the two *diagrams*. -/
@[no_expose] def affineIncidencePhaseTower [Nontrivial (chartRing (Z))] :
    (T D) ⋙ arithmeticPullback (cZ) (M) ≅ (T (Z)) := by
  have ft := chartParameter_locallyOfFiniteType (Z)
  let b := Spec.map (CommRingCat.ofHom ((chartMap (Z)).comp MvPolynomial.C))
  have : LocallyOfFiniteType b := ft
  have : LocallyOfFiniteType (freeChartProjection (Z) f) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType (chartRing (Z)) (Poly (chartRing (Z)) f)))
  have : IsNoetherian (affineFreeChart (Z) f) := { __ := LocallyOfFiniteType.isLocallyNoetherian (freeChartProjection (Z) f ≫ b) }
  apply regularResidualSheafTowerIso (phase (Z))
  · intro a
    have := phaseLevel_successor_epi (k := k) (phase D) a
    exact (arithmeticPullback (cZ) (M)).map_epi _
  · exact fun a ↦ ⟨E.affineIncidenceLevel h l D a⟩

end DimensionGrowth.Endpoint
