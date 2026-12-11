/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoIncidenceSum
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilFirstFiniteness

/-! Finiteness of the character-line summand of mod-two compact first
cohomology, on the same arithmetic compactification as the twisted dual. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "disc" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "c" => parameterCompactification κ disc
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k
local notation "v" => (Y).hom ≫ (c).j
local notation "Λ" => Level k 1
local notation "Const" => (constantSheaf (Y).left.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)
local notation "L" => levelSheaf (parameter m d e) (parameterCover_etale_over k m d e) 1
local notation "Lg" => levelSheaf (parameter (inc m) (inc d) (inc e)) (parameterCover_etale_over k (inc m) (inc d) (inc e)) 1
local notation "Dg" => torsionTwistedDual (inc m) (inc d) (inc e) 1 k
local notation "J" => arithmeticPullback (pencilLineProjection k) AddCommGrpCat.{0} ⋙ Sheaf.functorH.{0} _ 1
attribute [local instance] finiteCoverNormalization_open

theorem modTwoArithmeticCharacterFirst_finite :
    Finite (realizedModule (J) ((extensionByZero (C).j Λ).obj L)) := by
  have : IsIntegral (Y).left := modTwoProductCover_integral k (inc m) (inc d) (inc e)
  have : Etale (Y).hom := (Y).prop
  have : Finite {x : (c).Xbar // x ∉ Set.range (c).j} := Finite.of_equiv _ (discriminantBoundaryEquiv m d e)
  have : IsFinite (v).fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite κ disc (V:=(Y).left) (Y).hom
  have fin := integralParameterCover_first_finite disc (U := (Y).left) (Y).hom
  obtain ⟨I,_,sur,sheet,enum⟩ := modTwoProductCoverSheets (inc m) (inc d) (inc e) k
  let H := extensionByZero (c).j Λ ⋙
    sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} Λ) AddCommGrpCat.{0}) ⋙
      Sheaf.functorH.{0} (c).Xbar.smallEtaleTopology 1
  let coord := compactGroupRingCoordinates (v).toNormalization k (ZMod 2) 1
  have : Finite ((constantCompacts (v).toNormalization (ZMod 2) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2))) := fin
  have : Finite (AddCommGrpCat.of (Multiplicative k →
      (constantCompacts (v).toNormalization (ZMod 2) 1).obj (ModuleCat.of (ZMod 2) (ZMod 2)))) :=
    inferInstanceAs (Finite (Multiplicative k → _))
  have : Finite (compactCohomology (v).toNormalization Const 1) := Finite.of_injective _ coord.addCommGroupIsoToAddEquiv.injective
  let shapiro := normalizationCompactShapiro (Y).hom (c).j Const
    (integralParameterCover_coverLift disc (U := (Y).left) (Y).hom) 1
  let cover := permutationSchemeDirectImageIso Y Λ sur sheet enum
  have : Finite (H.obj (coverPermutationSheaf Λ Y)) := Finite.of_injective _
    (((H.mapIso cover).addCommGroupIsoToAddEquiv).trans shapiro).injective
  have odd : ringChar k≠2 := fun h ↦ by
    let : CharP k 2 := ringChar.of_eq h
    exact NeZero.ne (2:k) (CharP.cast_eq_zero k 2)
  let r : Retract Lg (Lg ⊞ Dg) := ⟨biprod.inl,biprod.fst,biprod.inl_fst⟩
  let s := (r.trans (modTwoCharacterSumRetract (inc m) (inc d) (inc e) k odd)).map H
  have : Finite (H.obj Lg) := Finite.of_injective s.i (show Function.LeftInverse s.r s.i from
    fun x ↦ ConcreteCategory.congr_hom s.retract x).injective
  let b := (extensionByZeroArithmeticIso (pencilProjection_isPullback m d e) Λ).app L ≪≫
    (extensionByZero (c).j Λ).mapIso (geometricCharacterLineIso m d e 1)
  let eqv := (arithmeticRealizationEquiv (pencilLineProjection k) ((extensionByZero (C).j Λ).obj L) 1).trans
    (moduleCohomologyEquiv b 1)
  have : Finite (moduleCohomology ((extensionByZero (c).j Λ).obj Lg) 1) := inferInstanceAs (Finite (H.obj Lg))
  exact Finite.of_injective _ eqv.injective

end DimensionGrowth.FixedSquareEllipticOpen
