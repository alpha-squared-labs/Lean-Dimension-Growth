/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotStrata
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactOpenCoordinates
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityPivotStrataExcision

/-! The terms of the compact localization sequences on a single affine
parameter chart in the actual incidence and first-unit coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange EtaleLinearHom
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {m f : ℕ} (D : Chart K m) (v : Fin f → Poly K m)
    {X : Scheme.{0}} (j : affineFreeChart D f ⟶ X) [IsOpenImmersion j]
    {R : Type} [CommRing R] {J : Type} [SmallCategory J] (T : J ⥤ ModSheaf (affineFreeChart D f) R)
local notation "pb" g:arg => arithmeticPullback g (ModuleCat.{0} R)
local notation "opens" L:arg => List.map (affinePivotOpen D f) L
local notation "images" L:arg => List.map (fun O ↦ j ''ᵁ O) (opens L)

private theorem affinePivot_locusList (L : List (Poly K m)) (x : affineFreeChart D f) :
    x ∈ Set.range (affineClosedPivot D f L) ↔ ∀ O ∈ opens L, x ∉ O := by
  rw [affineClosedPivot_locus]
  constructor
  · rintro h O mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact h p hp
  · intro h p hp
    exact h _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

local notation "cZ" => affineIncidenceInclusion D v
/-- The final boundary computes the whole coefficient tower restricted to the
simultaneous zero chart, in the induced compactification of that chart. -/
@[no_expose] def affineIncidenceBoundaryCohomology [QuasiCompact ((cZ) ≫ j)] (d : ℕ) :
    orderedBoundaryDiagram (images (List.ofFn v)) (T ⋙ extensionByZero j R) ⋙ fourierModuleCohomologyFunctor X R d ≅
      (T ⋙ pb (cZ)) ⋙ fourierCompactModuleFunctor ((cZ) ≫ j).toImage R d :=
  schematicPivotBoundaryCohomology (cZ) j _ (affinePivot_locusList D (List.ofFn v)) T d

variable (i : Fin f)
local notation "L" => earlierSlopes v i
local notation "c" => affineClosedPivot D f (L)
local notation "u" => affineOpenPivot (chartAppendEquations D (L)) f (v i)
local notation "O" => affinePivotOpen D f (v i)
local notation "a" => ((c) ⁻¹ᵁ (O)).ι
local notation "e" => affineUnitStratumIso D v i
local notation "t" => ((c) ≫ j).toImage


/-- The open term after the preceding pivots have been removed is the compact
coefficient diagram on the affine chart of the first invertible slope. -/
@[no_expose] def affineUnitStratumCohomology [QuasiCompact ((c) ≫ j)] (d : ℕ) :
    (orderedBoundaryDiagram (images (L)) (T ⋙ extensionByZero j R) ⋙ etaleModuleOpenRestriction (j ''ᵁ (O)).ι R ⋙
      extensionByZero (j ''ᵁ (O)).ι R) ⋙ fourierModuleCohomologyFunctor X R d ≅
    (T ⋙ pb ((u) ≫ (c))) ⋙ fourierCompactModuleFunctor ((e).hom ≫ (a) ≫ (t)) R d := by
  let w : (e).hom ≫ (a) ≫ (c) = (u) ≫ (c) := by rw [←Category.assoc,affineUnitStratumIso_fac]
  exact schematicPivotStratumCohomology (c) j (opens (L)) (affinePivot_locusList D (L)) (O) T d ≪≫
    Functor.isoWhiskerLeft T (compactOpenCoordinates (e) ((a) ≫ (c)) ((u) ≫ (c)) w ((a) ≫ (t)) R d)

end DimensionGrowth.EndpointOrthogonality
