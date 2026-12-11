/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilFirstPicard
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilFirstLattice
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurvePicardTorsionFinite

/-! Finiteness of compact first cohomology on the integral product cover of the
elliptic pencil. The degree-one arithmetic inverse limit is finite free over
the 2-adic integers, and every original additive character has finite-dimensional
first compact cohomology. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)] (D : Polynomial k)
  {U : Scheme.{0}} [IsIntegral U] (h : U ⟶ parameterOpen D) [IsFinite h] [Etale h]
local notation "c" => parameterCompactification k D
local notation "v" => h ≫ (c).j
attribute [local instance] finiteCoverNormalization_open

/-- The actual normalization of an integral finite étale parameter cover has
finite first compact cohomology with constant mod-two coefficients. -/
theorem integralParameterCover_first_finite [Finite {x : (c).Xbar // x ∉ Set.range (c).j}] :
    Finite (compactCohomology (v).toNormalization (constantModTwoModule U) 1) := by
  have : IsFinite (v).fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite k D h
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D h
  exact (integralParameterCover_first_finite_iff D h).mpr
    (geometricCurve_picardTwoTorsion_finite ((v).fromNormalization ≫ (c).p) dim)

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2 : κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3 : κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "D" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "c" => parameterCompactification κ D
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k
local notation "V" n:arg => arithmeticCompactLevel m d e n 1
attribute [local instance] finiteCoverNormalization_open

/-- The first precision of the arithmetic first compact group is finite for
every parameter triple of the pencil. -/
theorem arithmeticCompactModTwoFirst_finite : Finite (V 1) := by
  have : IsIntegral (Y).left := modTwoProductCover_integral k (inc m) (inc d) (inc e)
  have : Etale (Y).hom := (Y).prop
  have : Finite {x : (c).Xbar // x ∉ Set.range (c).j} := Finite.of_equiv _ (discriminantBoundaryEquiv m d e)
  exact @arithmeticCompactFirstLevel_finite_of_cover k _ _ _ _ m d e
    (integralParameterCover_first_finite D (U := (Y).left) (Y).hom)

/-- Finiteness as sets at every precision in the arithmetic first cohomology tower. -/
theorem arithmeticCompactLevelFirst_finite (n : ℕ) : Finite (V n) := by
  have := arithmeticCompactModTwoFirst_finite m d e
  induction n with
  | zero =>
    have : Subsingleton (V 0) := subsingleton_of_forall_eq 0 fun x ↦ by
      simpa using arithmeticCompactLevel_pow_annihilates m d e 0 1 x
    infer_instance
  | succ n ih =>
    obtain ⟨i,_,_,_,ker⟩ := arithmeticFirst_double_exact m d e n
    let g := (arithmeticFirstReductionToTwo m d e n).toAddMonoidHom
    have sur : Function.Surjective (fun x : V n ↦ (⟨i x,(ker (i x)).mpr ⟨x,rfl⟩⟩ : g.ker)) := by
      intro y
      obtain ⟨x,hx⟩ := (ker y.val).mp y.property
      exact ⟨x,Subtype.ext hx⟩
    exact g.finite_iff_finite_ker_range.mpr ⟨Finite.of_surjective _ sur,inferInstance⟩

/-- The integral inverse limit, restricted to the 2-adic integers, is finite free. -/
theorem arithmeticCompactFirst_finiteFree :
    Module.Finite ℤ_[2] (arithmeticCompactFirstLattice m d e) ∧
      Module.Free ℤ_[2] (arithmeticCompactFirstLattice m d e) := by
  have := arithmeticCompactModTwoFirst_finite m d e
  exact arithmeticCompactFirstLattice_finiteFree m d e

/-- Every character specialization of the actual arithmetic group, including
the trivial character, has finite-dimensional first compact cohomology. -/
theorem arithmeticCompactFirst_finite (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Module.Finite Coeff (arithmeticCompactGroup m d e ι ψ 1) := by
  have := arithmeticCompactModTwoFirst_finite m d e
  exact arithmeticCompactFirst_finite_of_modTwo m d e ι ψ

end DimensionGrowth.FixedSquareEllipticOpen
