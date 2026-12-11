/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedOrderFiniteRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteOrderRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSignedAdicCompactRows
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuotientScalarsLocallyConstant

/-! The original signed order diagram has finite lisse precision levels and a
realizable arithmetic monodromy in every finite étale compact row. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier EtaleLinearHom KummerSign ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  Sheaf.monoidalCategory isMonoidal_W_etaleModules
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (unit : IsUnit u) (two : IsUnit (2:A))
  (et : Algebra.Etale A (Cover u))
local notation "O" => ↥(characterOrder ι ψ)
local notation "P" => positivePrecision ⋙ signedPrecisionDiagram ι ψ u et r
local notation "V" => Spec (.of A)
local notation "R" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "q" n:arg => (orderLevelMap ι ψ ((n:ℕ)+1)).comp (modPow k (n+1))

include unit two in
/-- The actual positive precision system of signed order coefficients
is lisse over the order and killed at precision n by its defining dyadic power. -/
theorem signedPrecision_lisseExponent (t : ℕᵒᵖ) :
    IsFiniteTypeLocallyConstant (O) (V).smallEtaleTopology ((P).obj t) ∧
      (2^(t.unop+1) : ℕ) • 𝟙 ((P).obj t) = 0 := by
  let n := t.unop
  let A₀ := finiteEtaleSignedCoefficient (q n) u et r (originalOrderCharacter ι ψ n)
  let Q := (Ideal.span ({(2:O)} : Set (O)))^(n+1)
  have loc := finiteEtaleSignedCoefficient_lisse (q n) u et r (originalOrderCharacter ι ψ n) unit two
  have lift := (Stacks.ModuleSheaf.isFiniteTypeLocallyConstantModuleSheaf_restrictQuotientScalars_iff.{0,0,1,0}
    (V).smallEtaleTopology (O) Q A₀).mpr loc
  let sign := (extendCoeff (V) (characterOrderMap ι ψ).toRingHom).obj (signSheaf u et (Integral k))
  let up := sheafCompose (V).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
  have : up.Additive := ⟨by intros; rfl⟩
  exact ⟨isFiniteTypeLocallyConstant_congr _ _ (signedPrecisionDiagram_levelIso ι ψ u et r n).symm lift,
    coefficientAnnihilator_map (tensorCoefficientRight sign ⋙ up) (orderTraceDiagram_exponent ι ψ k r (n+1))⟩

variable [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A]
  (x : GeometricPoint (Spec (.of A))) (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
  {W : B.Scheme} [IsNoetherian W.obj] [IrreducibleSpace W.obj] (unib : IsGeometricallyUnibranch W.obj)
  (y : GeometricPoint W.obj) (g : B.obj (Spec (.of A)) hA ⟶ W)
  [IsFinite (B.inclusion.map g)] [Etale (B.inclusion.map g)]
  (J : CompactificationOf (Over.mk (B.inclusion.map g)))
local notation "X₀" => B.obj (V) hA
local notation "G" => signedOrderAdicSheaf (L:=k) ι ψ r u unit two x B hA
local notation "row" i:arg => (P) ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)
local instance : IsNoetherian (B.obj _ hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))

include unib x unit two in
/-- The finite étale base case on the whole normal character chart.
The output uses the original order and all its transition maps. -/
theorem signedFiniteEtaleOrderRows (odd : ringChar k ≠ 2) {K : Type} [Field K] [Fintype K]
    (f : W.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] (i : ℤ) :
    FiniteLissePrecisionAt ι ψ y (row i) ∧ isRealizableCharacterTower ι ψ y f (row i) := by
  have levels := signedPrecision_lisseExponent ι ψ r u unit two et
  have lc := fun n ↦ (levels n).1
  have kill (n : ℕᵒᵖ) : ∃ a : ℕ, (2^a : ℕ) • 𝟙 ((P).obj n) = 0 := ⟨n.unop+1,(levels n).2⟩
  have hr := (signedOrderAdic_weightZeroRealizable (L:=k) ι ψ r u unit two x B hA
    (B.inclusion.map g ≫ f) (Fintype.card K) (ι.comp (algebraMap ℚ_[2] Coeff))).2
  exact ⟨finiteEtaleOrderRows_finiteLisse ι ψ B unib y g J (P) lc kill i,
    finiteEtaleOrderRows_realizable ι ψ B unib y g J (P) lc kill f (G)
      (signedOrderAdic_isLisse (L:=k) ι ψ r u unit two x B hA) hr (𝟭 _)
      (DyadicallyIsogenous.of_iso (RatioLeray.signedPrecision_adicTowerIso ι ψ r u unit two et x B hA odd).symm) i⟩

end DimensionGrowth.Deligne
