/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilArithmeticFirstFinite
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilIntegralProduct
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralParameterCoverCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilGeometricTwistedDual
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleOddCoverCompactTrace

/-! Arithmetic first cohomology at precision one is a summand of the
compact cohomology of the normalized whole pencil cover, with finitely
many copies of the constant two-element coefficient group. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance (priority := 3000) firstCoverTwo : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance (priority := 3000) firstCoverThree : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "disc" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "c" => parameterCompactification κ disc
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k
local notation "v" => (Y).hom ≫ (c).j
local notation "Λ" => Level k 1
local notation "G" => torsionTwistedDual (inc m) (inc d) (inc e) 1 k
local notation "Const" => (constantSheaf (Y).left.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)
attribute [local instance] finiteCoverNormalization_open

/-- The only geometric finiteness needed at the first precision concerns
the constant two-element sheaf on the entire normalized product cover. -/
theorem arithmeticCompactFirstLevel_finite_of_cover
    [Finite (compactCohomology (v).toNormalization (constantModTwoModule (Y).left) 1)] :
    Finite (arithmeticCompactLevel m d e 1 1) := by
  have : IsIntegral (Y).left := modTwoProductCover_integral k (inc m) (inc d) (inc e)
  have : Etale (Y).hom := (Y).prop
  have : IsFinite (v).fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite κ disc (V := (Y).left) (Y).hom
  obtain ⟨T,_,sur,sheet,enum⟩ := modTwoProductCoverSheets (inc m) (inc d) (inc e) k
  let H := extensionByZero (c).j Λ ⋙
    sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} Λ) AddCommGrpCat.{0}) ⋙
      Sheaf.functorH.{0} (c).Xbar.smallEtaleTopology 1
  let coord := compactGroupRingCoordinates (v).toNormalization k (ZMod 2) 1
  have : Finite ((constantCompacts (v).toNormalization (ZMod 2) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2))) :=
    inferInstanceAs (Finite (compactCohomology (v).toNormalization (constantModTwoModule (Y).left) 1))
  have : Finite (AddCommGrpCat.of (Multiplicative k →
      (constantCompacts (v).toNormalization (ZMod 2) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2)))) :=
    inferInstanceAs (Finite (Multiplicative k → _))
  have : Finite (compactCohomology (v).toNormalization Const 1) :=
    Finite.of_injective _ coord.addCommGroupIsoToAddEquiv.injective
  let shapiro := normalizationCompactShapiro (Y).hom (c).j Const
    (integralParameterCover_coverLift disc (U := (Y).left) (Y).hom) 1
  let a := modTwoProductCoverIso (inc m) (inc d) (inc e) k ≪≫
    permutationSchemeDirectImageIso Y Λ sur sheet enum
  let b := ((H.mapIso a).addCommGroupIsoToAddEquiv).trans shapiro
  have : Finite (H.obj (modTwoCoverHom (inc m) (inc d) (inc e) k)) := Finite.of_injective _ b.injective
  have odd : ringChar k ≠ 2 := by
    intro h
    have : CharP k 2 := ringChar.of_eq h
    exact NeZero.ne (2:k) (CharP.cast_eq_zero k 2)
  let s := (modTwoCoverHomRetract (inc m) (inc d) (inc e) k odd).map H
  have hleft : Function.LeftInverse s.r s.i := fun x ↦ ConcreteCategory.congr_hom s.retract x
  have h : Function.Injective s.i := hleft.injective
  have : Finite (H.obj G) := Finite.of_injective _ h
  have : Finite (compactIntegralLevel k (inc m) (inc d) (inc e) (c) 1 1) := inferInstanceAs (Finite (H.obj G))
  exact Finite.of_injective _ (geometricArithmeticCompactLevelEquiv m d e 1 1).injective

/-- Finite-dimensionality after character specialization from constant
mod-two first compact cohomology on the normalized geometric cover. -/
theorem arithmeticCompactFirst_finite_of_cover (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    [Finite (compactCohomology (v).toNormalization (constantModTwoModule (Y).left) 1)] :
    Module.Finite Coeff (arithmeticCompactGroup m d e ι ψ 1) := by
  have := arithmeticCompactFirstLevel_finite_of_cover m d e
  exact arithmeticCompactFirst_finite_of_modTwo m d e ι ψ
end DimensionGrowth.FixedSquareEllipticOpen
