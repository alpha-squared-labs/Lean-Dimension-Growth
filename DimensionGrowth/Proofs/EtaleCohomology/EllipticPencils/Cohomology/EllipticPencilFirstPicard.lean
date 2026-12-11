/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteBoundaryFirst
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilFirstCoverFiniteness

/-! A single geometric Picard two-torsion group suffices for finiteness
of all character specializations of the arithmetic first cohomology. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)] (D : Polynomial k)
  {U : Scheme.{0}} [IsIntegral U] (h : U ⟶ parameterOpen D) [IsFinite h] [Etale h]
local notation "c" => parameterCompactification k D
local notation "v" => h ≫ (c).j
attribute [local instance] finiteCoverNormalization_open

theorem integralParameterCover_first_finite_iff [Finite {x : (c).Xbar // x ∉ Set.range (c).j}] :
    Finite (compactCohomology (v).toNormalization (constantModTwoModule U) 1) ↔
      Finite (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits (v).normalization) 1) 2).ker := by
  have : IsFinite (v).fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite k D h
  have : Finite {x : (v).normalization // x ∉ Set.range (v).toNormalization} :=
    finiteCoverNormalization_finiteBoundary h (c).j
  exact compactFirst_finite_iff_picardTwoTorsion (v).toNormalization ((v).fromNormalization ≫ (c).p)

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2 : k)] [NeZero (3 : k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance firstPicardTwo : NeZero (2 : κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance firstPicardThree : NeZero (3 : κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "D" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "c" => parameterCompactification κ D
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k
local notation "v" => (Y).hom ≫ (c).j
attribute [local instance] finiteCoverNormalization_open

/-- The group whose finiteness enters the inverse tower is independent
of the chosen character and of the coefficient embedding. -/
theorem arithmeticCompactFirst_finite_of_picardTwoTorsion (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (h : Finite (nsmulAddMonoidHom (α := Sheaf.H.{0} (etaleUnits (v).normalization) 1) 2).ker) :
    Module.Finite Coeff (arithmeticCompactGroup m d e ι ψ 1) := by
  have : IsIntegral (Y).left := modTwoProductCover_integral k (inc m) (inc d) (inc e)
  have : Etale (Y).hom := (Y).prop
  have : Finite {x : (c).Xbar // x ∉ Set.range (c).j} := Finite.of_equiv _ (discriminantBoundaryEquiv m d e)
  exact @arithmeticCompactFirst_finite_of_cover k _ _ _ _ m d e ι ψ
    ((integralParameterCover_first_finite_iff D (U := (Y).left) (Y).hom).mpr h)

end DimensionGrowth.FixedSquareEllipticOpen
