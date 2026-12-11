/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightSmoothCurveFamilyLocus
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightAdicRealizationDescent
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactTowerIsogenies
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterTowerLissity

/-! Compact image of a finite family of order towers along a smooth
affine relative curve. The intermediate stable models keep the weight
bounds and comparisons needed at the next curve step. -/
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
/-- One target open suffices for every input row of the finite family
and all compact degrees. On every further open base change, the stable
row is lisse, realizable, has weights at most the input bound plus the
degree, and is isogenous to the raw compact row with all transitions. -/
theorem curveOrderRows_stableCompanionsOnCommonOpen
    (model : ∀ t, DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 (G t)) (prec ⋙ D t ⋙ res X))
    (lc : ∀ t, FiniteLissePrecisionAt ι ψ x (D t))
    (re : ∀ t, isRealizableCharacterTower ι ψ x (arith) (D t))
    (ls : ∀ t, (G t).IsLisse)
    (wt : ∀ t, LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (arith) (G t) (p^n) (e₀) (w t)) :
    ∃ V₀ : W.obj.Opens, (V₀ : Set W.obj).Nonempty ∧
      ∀ (V Y : B.Scheme) [IsNoetherian V.obj] [IsNoetherian Y.obj]
      (j : V ⟶ W) [IsOpenImmersion (B.inclusion.map j)], Set.range (B.inclusion.map j).base ⊆ (V₀ : Set W.obj) →
      ∀ (a : Y ⟶ X) (g' : Y ⟶ V) [LocallyOfFiniteType (B.inclusion.map g')] [QuasiCompact (B.inclusion.map g')]
        [IsSeparated (B.inclusion.map g')] (J' : CompactificationOf (Over.mk (B.inclusion.map g'))),
        IsPullback (B.inclusion.map a) (B.inclusion.map g') (B.inclusion.map g) (B.inclusion.map j) →
        ∀ (t : I) (q : ℕ),
          let T := LAdicSheaf.higherDirectImageShriek B 2 g' J' (LAdicSheaf.inverseImage a (G t)) q
          let fV := B.inclusion.map j ≫ f
          T.IsLisse ∧ LAdicSheaf.IsIotaRealizable B V 2 fV T (e₀) ∧
            LAdicSheaf.IsPointwiseMixedOfWeightLE B V 2 fV T (p^n) (e₀) (w t+q) ∧
            DyadicallyIsogenous (LAdicSheaf.padicTower B V 2 T) (prec ⋙ (raw t j q) ⋙ res V) ∧
            ∀ [IrreducibleSpace V.obj], IsGeometricallyUnibranch V.obj → ∀ (y : GeometricPoint V.obj),
              FiniteLissePrecisionAt ι ψ y (raw t j q) → isRealizableCharacterTower ι ψ y fV (raw t j q) := by
  classical
  have real (t : I) := (characterTower_realizable_iff_adic_of_isogeny ι ψ B uni (arith) x (D t)
    prec (lc t).lisse (G t) (model t)).mp (re t)
  have : Nonempty W.obj := IrreducibleSpace.toNonempty
  have : Nonempty X.obj := IrreducibleSpace.toNonempty
  choose U ne good using fun t ↦ smoothCurveFamily_genericWeightLocus B p n card away (e₀) X W g f
    (G t) (w t) (ls t) (wt t) (real t)
  let V₀ := ⨅ t, U t
  have mem : genericPoint W.obj ∈ V₀ := by
    change genericPoint W.obj ∈ ((⨅ t, U t : W.obj.Opens) : Set W.obj)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun t ↦ ((genericPoint_spec W.obj).mem_open_set_iff (U t).isOpen).mpr
      (by simpa using ne t)
  refine ⟨V₀,⟨_,mem⟩,fun V Y _ _ j _ sub a g' _ _ _ J' sq t q ↦ ?_⟩
  obtain ⟨hl,hr,hw⟩ := good t V Y j (sub.trans (iInf_le U t)) a g' J' sq q
  have hmodel := compactOrderTower_adicIsogeny (algebraMap ℤ_[2] (O)) B g J g' J' a j sq (G t) (D t) prec q (model t)
  refine ⟨hl,hr,hw,hmodel,fun [_] uni' y l ↦ ?_⟩
  exact (characterTower_realizable_iff_adic_of_isogeny ι ψ B uni' (B.inclusion.map j ≫ f) y
    (raw t j q) prec l.lisse _ hmodel).mpr hr

end DimensionGrowth.Deligne
