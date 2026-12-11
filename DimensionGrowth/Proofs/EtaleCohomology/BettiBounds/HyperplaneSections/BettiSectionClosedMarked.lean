/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModel
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishingSpecialization
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionClosedMarkedProjective
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionClosedMarkedFibre
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderRepresentation
import StacksFrontier.AlgebraicGeometry.Flatness.Compactification.QuasiAffineSource

/-! A single finite hyperplane section in the genuine marked spatial chart
for the given arithmetic phase and its quadratic character. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
open MvPolynomial Stacks.EtaleCohomology Stacks.ProjectiveCohomology
namespace DimensionGrowth.BettiPhaseGraph
open BettiIncidenceBaseChange EllipticArtinSchreier WeilDeformation GenericFlag
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra sectionRestrictionPush sectionRestrictionSheaf
  restrictionMarkedIntegrallyClosed sectionRestrictionMarkedNoeth sectionRestrictionMarkedFiniteType
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 45000

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {d D : ℕ} (s : FinitePhaseSection k D (d+1)) (j : Fin (d+1)) (e : Fin (d+1) ≃ Option (Fin d))
    (v : Fin (d+1)) (w : Fin d) (mark : e v = some w)
local notation "ground" => s.field
local notation "Ω" => AlgebraicClosure (ground)
local notation "T" => MvPolynomial (Fin (d+1)) (Ω)
local notation "vars" => (X : Fin (d+1) → T)
local notation "R" => signedCoordinateRing (ground) v
local notation "original" => Spec (.of (R))
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "B" => parameterSite

/-- Excision at the projective pivots gives a finite good marked section
for the specified base point and quadratic twist, at every precision. -/
theorem markedClosedSection_of_pivots (x : GeometricPoint (original)) (odd : ringChar k ≠ 2)
    (pivots : ProjectivePivotExcisionAt (Ω) d 2) : MarkedClosedSection ι ψ s j e v w mark x odd := by
  classical
  have oddL : ringChar (ground) ≠ 2 := (Algebra.ringChar_eq k (ground)) ▸ odd
  have : NeZero (2:Ω) := ⟨Ring.two_ne_zero ((Algebra.ringChar_eq (ground) (Ω)) ▸ oddL)⟩
  let a := finSuccAboveEquiv j
  let inc := sp (markedChartSection j a e (vars) w v mark)
  let h := markedChartStructure (T) v
  let G := markedSectionTotalGeometry (Ω) (d+1) j a e (vars) w v mark
  have : IsNoetherian (Spec (.of (markedChartRing (T) v))) := G.noetherianAmbient
  have : IsClosedImmersion inc := G.immersion
  have : IsSeparated h := G.separated
  have : QuasiCompact h := G.quasiCompact
  have : LocallyOfFinitePresentation h := G.finitePresentation
  let π := h ≫ Spec.algebraMap (Ω) (T)
  have : SmoothOfRelativeDimension ((d+1+d)+1) π := G.smoothAmbient
  have : SmoothOfRelativeDimension (d+1+d) (inc ≫ π) := G.smoothSection
  let J := G.ambientCompactification.choose
  let jΩ := markedProjectiveSpatialChart j a e (Ω) v
  let jT := markedProjectiveSpatialChart j a e (T) v
  let χ := sp (markedChartBaseChange v (C : (Ω) →+* T))
  let α := sp (signedCoordinateChange (ground) (Ω) v).toRingHom
  let κ := sp (markedChartBaseChange v (spatialParameterCoefficients (ground) (Ω) (d+1)))
  let o := (markedSectionComplement j a e (Ω) v).ι
  let z := jT ∣_ (incidenceComplement (projectiveIncidence (vars)))
  let S := (B).obj (original) (signedCoordinate_small v (B))
  let P := algebraMap (Poly (ground) (d+1)) (R) s.phase
  let unit := algebraMap (Poly (ground) (d+1)) (R) (X v)
  have hu : IsUnit unit := IsLocalization.Away.algebraMap_isUnit _
  have two := signedCoordinate_two v oddL
  let ρ := signedOrderRepresentation (L:=s.field) ι ψ P unit hu two x
  have hρ := signedOrderRepresentation_continuous (L:=s.field) ι ψ P unit hu two x
  obtain ⟨M,fd,y,_,all⟩ := oneRow_exists_closedParameter_sectionModelSurjections_of_pivots
    (adj:=sectionRestrictionPush) (shV:=sectionRestrictionSheaf) (shT:=inferInstance)
    (B) S x ρ hρ κ o (ground) inc (markedSectionComplement_ranges j a e (Ω) v w mark)
    π (d+1+d) h J jΩ jT χ (markedSpatialParameterSquare j a e (Ω) v) z
    (markedSectionComplement_isPullback j a e (Ω) v) (markedProjectiveSpatialChart_structure j a e (T) v).symm
    α (markedTotal_spatial_map (Ω) v (ground)) pivots
  let yΩ : Fin (d+1) → Ω := fun r ↦ (y r : Ω)
  let i := sp (markedSectionMap j a e yΩ v w mark).toRingHom
  let p := Spec.algebraMap (Ω) (signedCoordinateRing (Ω) v)
  let fibre {n : ℕ} (u : Fin n) := sp (markedChartBaseChange u (spatialParameterValue (Ω) (d+1) yΩ))
  have ht : i ≫ p = Spec.algebraMap (Ω) (signedCoordinateRing (Ω) w) :=
    markedClosedSectionStructure j a e (Ω) v w mark yΩ
  have : LocallyOfFiniteType (i ≫ p) := ht ▸ inferInstance
  have : IsSeparated (i ≫ p) := ht ▸ inferInstance
  have : QuasiCompact (i ≫ p) := ht ▸ inferInstance
  let jX := (exists_quasiCompact_compactificationOf_of_isQuasiAffine p).choose
  let jZ := (exists_quasiCompact_compactificationOf_of_isQuasiAffine (i ≫ p)).choose
  refine ⟨M,fd,y,jX,jZ,?_⟩
  exact all (fibre v) p (markedClosedAmbientSquare (Ω) v yΩ) jX (fibre w) i
    (markedClosedSectionSquare j a e (Ω) v w mark yΩ) jZ (markedClosedSection_comm j a e (Ω) v w mark yΩ) α
    (marked_spatial_fibre (ground) (Ω) (d+1) v yΩ)

end DimensionGrowth.BettiPhaseGraph
