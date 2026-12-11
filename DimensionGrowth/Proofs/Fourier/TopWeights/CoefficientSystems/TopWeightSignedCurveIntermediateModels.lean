/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightAdicRealizationDescent
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactTowerIsogenies
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedCompactOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedOrderCurveRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericPrecisionRows
import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSignedAdicCompactRows

/-! On the first curve chart, the signed compact rows carry the stable
models, weight bounds and arithmetic companions for the next curve. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K A : Type} [Field k] [Fintype k] [Field K] [Fintype K] [CommRing A] [Algebra k A]
    [Nontrivial A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (unit : IsUnit u) (two : IsUnit (2:A))
    (et : Algebra.Etale A (Cover u)) (x : GeometricPoint (Spec (.of A))) (B : BigEtaleSite.{0})
    (hA : B.Contains (Spec (.of A))) (W : B.Scheme) [IsNoetherian W.obj] [IsReduced W.obj] [IrreducibleSpace W.obj]
    (g : B.obj (Spec (.of A)) hA ⟶ W) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] [IsAffineHom (B.inclusion.map g)] [SmoothOfRelativeDimension 1 (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : W.obj ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
local notation "X₀" => B.obj (Spec (.of A)) hA
local notation "O" => ↥(characterOrder ι ψ)
local notation "P" => positivePrecision ⋙ signedPrecisionDiagram ι ψ u et r
local notation "G" => signedOrderAdicSheaf (L:=k) ι ψ r u unit two x B hA
local notation "i₀" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "row" i:arg => (P) ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)


include unit two x in
/-- Every cartesian restriction to the chosen intermediate open provides
the stable models and comparisons for all the inner degrees at once. -/
theorem signedCurveRows_stableModelsOnOpen (odd : ringChar k ≠ 2)
    (p n : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K = p^n) (hp : 2 ≠ p) :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj]
      (j : V ⟶ W) [IsOpenImmersion (B.inclusion.map j)], Set.range (B.inclusion.map j).base ⊆ (V₀ : Set W.obj) →
      ∀ (a : Y ⟶ (X₀)) (g' : Y ⟶ V) [LocallyOfFiniteType (B.inclusion.map g')]
        [QuasiCompact (B.inclusion.map g')] [IsSeparated (B.inclusion.map g')] (J' : CompactificationOf (Over.mk (B.inclusion.map g'))),
        IsPullback (B.inclusion.map a) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map j) →
        ∀ [IrreducibleSpace V.obj], IsGeometricallyUnibranch V.obj → ∀ (y : GeometricPoint V.obj) (i : ℕ),
          let T := LAdicSheaf.higherDirectImageShriek B 2 g' J' (LAdicSheaf.inverseImage a (G)) i
          let D := (row i) ⋙ etaleModuleInverseImage (O) (B.inclusion.map j)
          let fV := B.inclusion.map j ≫ f
          FiniteLissePrecisionAt ι ψ y D ∧ isRealizableCharacterTower ι ψ y fV D ∧
            T.IsLisse ∧ LAdicSheaf.IsPointwiseMixedOfWeightLE B V 2 fV T (p^n) (i₀) i ∧
            DyadicallyIsogenous (LAdicSheaf.padicTower B V 2 T)
              (D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) V.obj) := by
  have : Smooth (B.inclusion.map g) := SmoothOfRelativeDimension.smooth 1 _
  have : AlgebraicGeometry.IsNoetherian (X₀).obj := inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of A)))
  obtain ⟨O₁,n₁,lisse⟩ := signedCompactOrder_genericLisse ι ψ r u et B hA W (B.inclusion.map g) J unit odd
  obtain ⟨O₂,n₂,rows⟩ := signedOrderAdic_curveRowCompanions (L:=k) ι ψ r u unit two x B hA p n card hp (i₀) W g f
  refine ⟨O₁ ⊓ O₂,nonempty_preirreducible_inter O₁.isOpen O₂.isOpen n₁ n₂,?_⟩
  intro V Y _ _ j _ sub a g' _ _ _ J' sq _ uni y i
  let v := B.inclusion.map j
  let D := (row i) ⋙ etaleModuleInverseImage (O) v
  let T := LAdicSheaf.higherDirectImageShriek B 2 g' J' (LAdicSheaf.inverseImage a (G)) i
  have model := compactOrderTower_adicIsogeny (algebraMap ℤ_[2] (O)) B g J g' J' a j sq (G) (P) (𝟭 _) i
    (DyadicallyIsogenous.of_iso (RatioLeray.signedPrecision_adicTowerIso ι ψ r u unit two et x B hA odd).symm)
  obtain ⟨ls,re,wt,_⟩ := rows V Y j (sub.trans inf_le_right) a g' J' sq i
  have lc : FiniteLissePrecisionAt ι ψ y D := by
    apply finiteLissePrecision_of_dyadicExponents ι ψ uni y D (lisse v (sub.trans inf_le_left) i)
    intro d
    let F := lowerShriekHomology (O) (B.inclusion.map g) J i ⋙ etaleModuleInverseImage (O) v
    have kill : (2^(d.unop+1) : ℕ) • 𝟙 ((P).obj d) = 0 := selectedOrderDiagram_exponent r u OpenClosedCut.retain ι ψ et d
    exact ⟨d.unop+1,EtaleCompactSections.coefficientAnnihilator_map F kill⟩
  exact ⟨lc,(characterTower_realizable_iff_adic_of_isogeny ι ψ B uni (v ≫ f) y D (𝟭 _) lc.lisse T model).mpr re,ls,wt,model⟩

end DimensionGrowth.Deligne
