/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveOrderRowTransport

/-! Arithmetic companions on the actual parameter opens for the compact
images of a finite family of realizable character-order towers. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
  Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (p n : ℕ) [Fact p.Prime] [CharP K p]
  (card : Fintype.card K = p^n) (away : 2 ≠ p)
  (B : BigEtaleSite.{0}) {X W : B.Scheme} [IsNoetherian X.obj] [IrreducibleSpace X.obj]
  (uni : IsGeometricallyUnibranch X.obj) (x : GeometricPoint X.obj)
  [IsNoetherian W.obj] [IsReduced W.obj] [IrreducibleSpace W.obj]
  (g : X ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]
  [SmoothOfRelativeDimension 1 (B.inclusion.map g)] [IsAffineHom (B.inclusion.map g)]
  (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : W.obj ⟶ Spec (.of K))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  {I : Type} [Finite I]
  (D : I → ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
  (G : I → LAdicSheaf.{0,1} B X 2) (w : I → ℤ)
  (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial]
local notation "O" => ↥(characterOrder ι ψ)
local notation "e₀" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "res" Z:arg => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (Z).obj
local notation "raw" t:arg j:arg q:arg => ((D t) ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (q)) ⋙
  etaleModuleInverseImage.{0,0} (O) (B.inclusion.map (j))
local notation "arith" => B.inclusion.map g ≫ f

include uni card away in
/-- For every smaller open, instantiate the cartesian chart of the curve
family by its actual inverse-image open. -/
theorem curveOrderRows_realizableOnOpen
    (model : ∀ t, DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 (G t)) (prec ⋙ D t ⋙ res X))
    (lc : ∀ t, FiniteLissePrecisionAt ι ψ x (D t))
    (re : ∀ t, isRealizableCharacterTower ι ψ x (arith) (D t))
    (ls : ∀ t, (G t).IsLisse)
    (wt : ∀ t, LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (arith) (G t) (p^n) (e₀) (w t)) :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (U : W.obj.Opens), U ≤ V₀ → ∀ [IrreducibleSpace U.toScheme],
        IsGeometricallyUnibranch U.toScheme → ∀ (y : GeometricPoint U.toScheme) (t : I) (q : ℕ),
        let S := ((D t) ⋙ lowerShriekHomology (O) (B.inclusion.map g) J q) ⋙ etaleModuleInverseImage (O) U.ι
        FiniteLissePrecisionAt ι ψ y S → isRealizableCharacterTower ι ψ y (U.ι ≫ f) S := by
  obtain ⟨V₀,ne,good⟩ := curveOrderRows_stableCompanionsOnCommonOpen ι ψ p n card away B uni x g J f D G w prec model lc re ls wt
  refine ⟨V₀,ne,fun U sub _ u y t q l ↦ ?_⟩
  let h : X.obj ⟶ W.obj := B.inclusion.map g
  let Z : X.obj.Opens := h ⁻¹ᵁ U
  let V := B.obj U.toScheme (BigEtaleOver.contains_opens B W.property U)
  let Y := B.obj Z.toScheme (BigEtaleOver.contains_opens B X.property Z)
  let j : V ⟶ W := ObjectProperty.homMk U.ι
  let a : Y ⟶ X := ObjectProperty.homMk Z.ι
  let g' : Y ⟶ V := ObjectProperty.homMk (h ∣_ U)
  have : IsOpenImmersion (B.inclusion.map j) := inferInstanceAs (IsOpenImmersion U.ι)
  have : LocallyOfFiniteType (B.inclusion.map g') := inferInstanceAs (LocallyOfFiniteType (h ∣_ U))
  have : QuasiCompact (B.inclusion.map g') := inferInstanceAs (QuasiCompact (h ∣_ U))
  have : IsSeparated (B.inclusion.map g') := inferInstanceAs (IsSeparated (h ∣_ U))
  have : IsLocallyNoetherian X.obj := @IsNoetherian.toIsLocallyNoetherian X.obj inferInstance
  have : IsLocallyNoetherian W.obj := @IsNoetherian.toIsLocallyNoetherian W.obj inferInstance
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace Z.toScheme := Z.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : IsNoetherian V.obj := { __ := isLocallyNoetherian_of_isOpenImmersion U.ι }
  have : IsNoetherian Y.obj := { __ := isLocallyNoetherian_of_isOpenImmersion Z.ι }
  have : IrreducibleSpace V.obj := inferInstanceAs (IrreducibleSpace U.toScheme)
  have sq : IsPullback (B.inclusion.map a) (B.inclusion.map g') h (B.inclusion.map j) := (isPullback_morphismRestrict h U).flip
  have inside : Set.range (B.inclusion.map j).base ⊆ (V₀ : Set W.obj) := by
    change Set.range U.ι.base ⊆ _
    rw [Scheme.Opens.range_ι]
    exact sub
  exact (good V Y j inside a g' (J.baseChange sq) sq t q).2.2.2.2 u y l

end DimensionGrowth.Deligne
