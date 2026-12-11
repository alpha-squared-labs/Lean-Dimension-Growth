/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightCompositeRealizableRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightBaseChangedCompactRows

/-! The finite étale step of the generic fibre induction is only finite
étale after the parameter restriction. Compare its native arithmetic rows
with the original order towers restricted from the full base. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (B : BigEtaleSite.{0}) {X Y U V : B.Scheme} [IsNoetherian X.obj] [IsNoetherian U.obj] [IsNoetherian V.obj]
    [IrreducibleSpace V.obj] (unib : IsGeometricallyUnibranch V.obj) (y : GeometricPoint V.obj)
    (g : X ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (j : V ⟶ Y) [IsOpenImmersion (B.inclusion.map j)] (u : U ⟶ X) (h : U ⟶ V)
    [IsFinite (B.inclusion.map h)] [Etale (B.inclusion.map h)] (L : CompactificationOf (Over.mk (B.inclusion.map h)))
    (sq : IsPullback (B.inclusion.map u) (B.inclusion.map h) (B.inclusion.map g) (B.inclusion.map j))
    (f : Y.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
local notation "O" => ↥(characterOrder ι ψ)
local notation "e₀" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "pull" a:arg => etaleModuleInverseImage.{0,0} (O) (B.inclusion.map (a))
local notation "row" i:arg => (D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)) ⋙ pull j
local notation "res" X:arg => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (X).obj

include sq unib L in
/-- A finite étale parameter chart yields the original restricted compact
row at all integer degrees; the original morphism may have positive-dimensional
fibres outside this chart. -/
theorem finiteEtaleOrderRows_onParameter
    (lc : ∀ t, IsFiniteTypeLocallyConstant (O) X.obj.smallEtaleTopology (D.obj t))
    (kill : ∀ t, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (D.obj t) = 0) (G : LAdicSheaf.{0,1} B X 2)
    (lisse : G.IsLisse) (real : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G (e₀))
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G) (prec ⋙ D ⋙ res X)) (i : ℤ) :
    FiniteLissePrecisionAt ι ψ y (row i) ∧ isRealizableCharacterTower ι ψ y (B.inclusion.map j ≫ f) (row i) := by
  have noeth : IsNoetherian (B.inclusion.obj V) := ‹IsNoetherian V.obj›
  let : CompactSpace (B.inclusion.obj V) := noeth.toCompactSpace
  let : QuasiSeparatedSpace (B.inclusion.obj V) := @IsLocallyNoetherian.quasiSeparatedSpace _ noeth.toIsLocallyNoetherian
  have : IsOpenImmersion (B.inclusion.map u) := MorphismProperty.of_isPullback sq.flip inferInstance
  have ht (t : ℕᵒᵖ) : ∃ n : ℕ, 0 < n ∧ n • 𝟙 (D.obj t) = 0 := by
    obtain ⟨n,eq⟩ := kill t
    exact ⟨2^n,by positivity,eq⟩
  have exp (t : ℕᵒᵖ) : ∃ n : ℕ, (2^n : ℕ) • 𝟙 ((pull u).obj (D.obj t)) = 0 := by
    obtain ⟨n,eq⟩ := kill t
    exact ⟨n,by rw [←(pull u).map_id,←Functor.map_nsmul,eq,Functor.map_zero]⟩
  have lv := finiteEtaleOrderRows_finiteLisse ι ψ B unib y h L (D ⋙ pull u)
    (fun t ↦ isFiniteTypeLocallyConstant_sheafPullback _ _ (O) (Stacks.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map u))
      (CoverPreserving.of_isContinuous _ _ _) _ (lc t)) exp i
  let e := compactRow_arbitraryBaseChangeIso sq J L D ht i
  have l := FiniteLissePrecisionAt.of_iso ι ψ y lv e
  refine ⟨l,?_⟩
  cases i with
  | negSucc n =>
    let ht' := negativeCompactOrderRows ι ψ unib y (B.inclusion.map j ≫ f) (B.inclusion.map h) L (D ⋙ pull u) _ (Int.negSucc_lt_zero n)
    exact characterTower_realizable_of_iso ι ψ unib y _ e lv l ht'.2
  | ofNat n =>
    let T := LAdicSheaf.higherDirectImageShriek B 2 h L (LAdicSheaf.inverseImage u G) n
    have act := compactOrderTower_adicIsogeny (algebraMap ℤ_[2] (O)) B g J h L u j sq G D prec n model
    have closed := mem_closedPoints_of_isOpenImmersion (B.inclusion.map u) (B.inclusion.map g ≫ f)
    have r := LAdicSheaf.IsIotaRealizable.inverseImage 2 (B.inclusion.map g ≫ f) u real closed
    have eq : B.inclusion.map u ≫ B.inclusion.map g ≫ f = B.inclusion.map h ≫ B.inclusion.map j ≫ f := by
      rw [←Category.assoc,sq.w,Category.assoc]
    simp only [eq] at r
    have re := (finiteEtale_compactRows_lisseRealizable B h L (LAdicSheaf.inverseImage u G) (B.inclusion.map j ≫ f) (e₀)
      (lisse.inverseImage u) r n).2
    exact (characterTower_realizable_iff_adic_of_isogeny ι ψ B unib (B.inclusion.map j ≫ f) y (row n) prec l.lisse T act).mpr re

end DimensionGrowth.Deligne
