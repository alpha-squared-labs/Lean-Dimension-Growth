/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleFunctionFieldHigherUnits
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneAdicComparison

/-! The simultaneous degree-three and degree-four test used in `Claim.topDegreeTwists` on
the normalization of the entire additive cover of the plane-curve chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K k A : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field k] [Fintype k]
  [CommRing A] [IsDomain A] [Algebra k A] (r : A) [IsDomain (Cover k r)]
  (D : K[X]) (g : Spec (.of A) ⟶ parameterOpen D) [IsFinite g] [Etale g]
local notation "Z" => siteObject k r (finiteEtale_fibre k A r).1
local notation "h" => (Z).hom ≫ g
local notation "c" => parameterCompactification K D
local notation "C" => ((h) ≫ (c).j).normalization

local instance : IsIntegral (Z).left := inferInstanceAs (IsIntegral (Spec (.of (Cover k r))))
local instance : IsFinite (Z).hom := by
  let : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
local instance : IsIntegral C :=
  inferInstanceAs (IsIntegral (Scheme.Hom.normalization (X := (Z).left) ((h) ≫ (c).j)))

local notation "pC" => ((h) ≫ (c).j).fromNormalization ≫ (c).p
local instance : Etale (Z).hom := (Z).prop
local instance : IsFinite (h) := inferInstanceAs (IsFinite ((Z).hom ≫ g))
local instance : Etale (h) := inferInstanceAs (Etale ((Z).hom ≫ g))
local instance : IsFinite ((h) ≫ (c).j).fromNormalization :=
  ParameterProjectiveLine.parameterCover_normalization_finite K D (V := (Z).left) (h)
local instance : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (pC)

private theorem properCover_dim : topologicalKrullDim C = 1 :=
  (integralParameterCover_smooth D (U := (Z).left) (h)).1

/-- Exact criterion for the two positive degrees still used by the
trace-rank comparison. Both generic-unit groups are computed on the
base normalization, with the direct image from its own generic point. -/
theorem properCover_three_four_genericUnits_iff :
    (Subsingleton (properCoverCohomology (k := k) r D g 1 3) ∧
      Subsingleton (properCoverCohomology (k := k) r D g 1 4)) ↔
    Function.Bijective (nsmulAddMonoidHom (α := genericUnitsCohomology C 3) 2) ∧
    Function.Injective (nsmulAddMonoidHom (α := genericUnitsCohomology C 4) 2) := by
  exact geometricCurve_modTwo_three_four_iff (pC) (properCover_dim r D g) (twoUnit_of_base (pC))

/-- The two field bounds give the ordinary vanishings on the entire proper normalization. -/
theorem properCover_three_four_of_functionFields (fields : functionFieldUpperUnitBounds K) :
    Subsingleton (properCoverCohomology (k := k) r D g 1 3) ∧
    Subsingleton (properCoverCohomology (k := k) r D g 1 4) :=
  geometricCurve_modTwo_three_four_of_finiteExtensions (pC) (properCover_dim r D g) (twoUnit_of_base (pC)) fields

/-- On the proper normalization of the entire additive torsor, every constant
binary coefficient group is zero above the dimension-two bound. -/
theorem properCover_binary_H_ge_three (d a : ℕ) :
    Subsingleton (properCoverCohomology (k := k) r D g a (d+3)) :=
  geometricCurve_binary_H_ge_three (pC) (properCover_dim r D g) (twoUnit_of_base (pC)) d a

end DimensionGrowth
