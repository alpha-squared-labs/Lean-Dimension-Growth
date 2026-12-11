/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilSinglePuncture
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveModTwoDegreeEquiv

/-! Top-degree vanishing for the geometric cohomology of the actual
arithmetic character twist on the discriminant open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)] (D : Polynomial k)
  {U : Scheme.{0}} [IsIntegral U] (h : U ⟶ parameterOpen D) [IsFinite h] [Etale h]
local notation "c" => parameterCompactification k D
local notation "v" => h ≫ (c).j

/-- A closed point with the required vanishing exists on the actual
normalization of every integral finite étale cover of a parameter open. -/
theorem integralParameterCover_exists_acyclicPuncture :
    ∃ o : closedPoints (v).normalization,
      Subsingleton (Sheaf.H.{0} (constantModTwoAbelian (curvePuncture o)) 2) := by
  have : IsFinite (v).fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite k D h
  let f := (v).fromNormalization ≫ (c).p
  have : IsProper f := inferInstanceAs (IsProper ((v).fromNormalization ≫ (c).p))
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D h
  obtain ⟨o,_,closed⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := (v).normalization))
  exact ⟨⟨o,closed⟩,geometricCurve_puncture_H2_zero f dim ⟨o,closed⟩⟩

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2 : k)] [NeZero (3 : k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance secondVanishingTwo : NeZero (2 : κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance secondVanishingThree : NeZero (3 : κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "D" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k

/-- For every nontrivial original character and every pencil parameter
triple, the arithmetic compact group in degree two vanishes. -/
theorem arithmeticCompactSecond_zero (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p) (nt : ψ ≠ 1) :
    IsZero (arithmeticCompactGroup m d e ι ψ 2) := by
  have : IsIntegral (Y).left := modTwoProductCover_integral k (inc m) (inc d) (inc e)
  have : Etale (Y).hom := (Y).prop
  obtain ⟨o,van⟩ := integralParameterCover_exists_acyclicPuncture D (U := (Y).left) (Y).hom
  exact arithmeticCompactSecond_of_singlePuncture m d e ι ψ large nt o van

end DimensionGrowth.FixedSquareEllipticOpen
