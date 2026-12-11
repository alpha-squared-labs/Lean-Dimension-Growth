/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteOrderParameterRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightCommonRealizableOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen

/-! The relative dimension zero smooth branch is generically finite étale.
Choose a parameter open and recover the full original order compact rows. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.ConstantSheaf Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 270000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (B : BigEtaleSite.{0}) {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]
    (g : X ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : Y.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
local notation "O" => ↥(characterOrder ι ψ)
local notation "row" i:arg => D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)
variable (lc : ∀ t, IsFiniteTypeLocallyConstant (characterOrder ι ψ) X.obj.smallEtaleTopology (D.obj t))
    (kill : ∀ t, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (D.obj t) = 0) (G : LAdicSheaf.{0,1} B X 2)
    (lisse : G.IsLisse) (real : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G (ι.comp (algebraMap ℚ_[2] Coeff)))
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G)
      (prec ⋙ D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (characterOrder ι ψ)) X.obj))

omit [IsSeparated (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)] in
include lc kill lisse real model in
/-- Finite étaleness is only required on this specified parameter open.
The restricted tower still uses the original compactification and coefficients. -/
theorem finiteEtaleOrderRows_onOpen (U : Y.obj.Opens) [IrreducibleSpace U.toScheme] (unib : IsGeometricallyUnibranch U.toScheme)
    (y : GeometricPoint U.toScheme) [IsFinite ((B.inclusion.map g) ∣_ U)] [Etale ((B.inclusion.map g) ∣_ U)] (i : ℤ) :
    finiteRealizableOnOpen ι ψ f (row i) U y := by
  let g₀ : X.obj ⟶ Y.obj := B.inclusion.map g
  let V := g₀ ⁻¹ᵁ U
  let Y' := B.obj U.toScheme (BigEtaleOver.contains_opens B Y.property U)
  let X' := B.obj V.toScheme (BigEtaleOver.contains_opens B X.property V)
  let j : Y' ⟶ Y := ObjectProperty.homMk U.ι
  let a : X' ⟶ X := ObjectProperty.homMk V.ι
  let h : X' ⟶ Y' := ObjectProperty.homMk (g₀ ∣_ U)
  have : IsOpenImmersion (B.inclusion.map j) := inferInstanceAs (IsOpenImmersion U.ι)
  have : IsLocallyNoetherian X.obj := @IsNoetherian.toIsLocallyNoetherian X.obj inferInstance
  have : IsLocallyNoetherian Y.obj := @IsNoetherian.toIsLocallyNoetherian Y.obj inferInstance
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian Y'.obj := { __ := isLocallyNoetherian_of_isOpenImmersion U.ι }
  have : IsNoetherian X'.obj := { __ := isLocallyNoetherian_of_isOpenImmersion V.ι }
  have : IrreducibleSpace Y'.obj := inferInstanceAs (IrreducibleSpace U.toScheme)
  have : IsFinite (B.inclusion.map h) := inferInstanceAs (IsFinite ((B.inclusion.map g) ∣_ U))
  have : Etale (B.inclusion.map h) := inferInstanceAs (Etale ((B.inclusion.map g) ∣_ U))
  have sq : IsPullback (B.inclusion.map a) (B.inclusion.map h) g₀ (B.inclusion.map j) := (isPullback_morphismRestrict g₀ U).flip
  exact finiteEtaleOrderRows_onParameter ι ψ B unib y g J j a h (J.baseChange sq) sq f D lc kill G lisse real prec model i

omit [IsSeparated (B.inclusion.map g)] in
include lc kill lisse real model in
/-- A quasi-compact étale family over a normal integral parameter
base has realizable finite lisse compact rows on a common dense affine open,
at all marks and in all integer degrees. -/
theorem etaleOrderRows_denseCompactRows [IsIntegral Y.obj] [IsNormal Y.obj] [Etale (B.inclusion.map g)] :
    ∃ W : Y.obj.Opens, IsAffineOpen W ∧ (W : Set Y.obj).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (w : GeometricPoint W.toScheme)
      (i : ℤ), finiteRealizableOnOpen ι ψ f (row i) W w := by
  let g₀ : X.obj ⟶ Y.obj := B.inclusion.map g
  have : Nonempty Y.obj := IrreducibleSpace.toNonempty
  obtain ⟨U,dense,fin⟩ := exists_dense_open_isFinite_of_quasiFinite g₀
  obtain ⟨x,hx⟩ := dense.nonempty
  obtain ⟨W,aff,hW,sub⟩ := exists_isAffineOpen_mem_and_subset hx
  have : Nonempty U.toScheme := ⟨⟨x,hx⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  let y := geometricPointAt U.toScheme ⟨x,hx⟩
  refine ⟨W,aff,⟨x,hW⟩,?_⟩
  intro ir w i
  exact finiteRealizableOnOpen_of_le ι ψ f (row i) W U sub w y
    (finiteEtaleOrderRows_onOpen ι ψ B g J f D lc kill G lisse real prec model U isGeometricallyUnibranch_of_isNormal y i)

end DimensionGrowth.Deligne
