/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalParameterOrderCut
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuotientScalarsLocallyConstant

/-! The order-linear compact rows of the original cells, independently
of the compactification chosen for their projection. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val))
    {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
local notation "A₀" => (Poly K p ⧸ Q.asIdeal)
local notation "S₀" => Localization.Away (Ideal.Quotient.mk Q.asIdeal h)
local notation "T₀" => originalParameterCellRing s a θ Q h
local notation "t₀" => originalParameterCellInclusion s a θ Q h
local notation "g₀" => originalParameterCellMap s a θ Q h
local notation "b₀" => (g₀).comp (Polynomial.C : S₀ →+* Polynomial (S₀))
local notation "c₀" => (algebraMap (A₀) (S₀)).comp (Ideal.Quotient.mk Q.asIdeal)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "X₀" => Spec (.of (S₀))
local notation "u" => integralSignedGraphWeightIndex p n
local notation "keep" => integralSignedGraphParameterIndex p n
local notation "old" => integralSignedCellProjection s a (u) (keep)
local notation "coord" i:arg => (t₀) (integralSignedCellCoordinate s (p+n+2) a (u) i)
local notation "weight" => coord (u)
local notation "value" => coord ((0 : Fin 2).natAdd (p+n))
local notation "et" => (KummerSign.cover_finiteEtale (weight) ((integralSignedCell_units s (p+n+2) a (u)).2.map (t₀))
  (by simpa only [map_ofNat] using (integralSignedCell_units s (p+n+2) a (u)).1.map (t₀))).1
attribute [local instance] baseScalar cellExtension cellScalar cellTower

/-- The genuine raw mask cells are Noetherian over each parameter component. -/
theorem originalParameterCell_isNoetherian : IsNoetherian (Spec (T₀)) := by
  have := integralSignedCellProjection_finitePresentation s a (u) (keep)
  have sq := originalParameterCell_parameterSquare s a θ Q h
  have eq : sp (b₀) = (sp (g₀)) ≫ Spec.algebraMap (S₀) (Polynomial (S₀)) := by
    rw [Spec.algebraMap,←Spec.map_comp]; rfl
  have : LocallyOfFiniteType (sp (b₀)) := by
    rw [eq]
    exact MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType) sq inferInstance
  have : IsLocallyNoetherian (Spec (T₀)) := LocallyOfFiniteType.isLocallyNoetherian (sp (b₀))
  exact ⟨⟩

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "qI" n:arg => (Ideal.span ({(2:O)} : Set (O)))^((n:ℕ)+1)

/-- All finite-level estimates on a raw nonempty cell compute its compact
row over the fixed order. -/
theorem originalParameterCellOrderData.compactOrderLisse [Nontrivial (T₀)]
    (data : originalParameterCellOrderData s a θ Q h ι ψ)
    (J : CompactificationOf (Over.mk (sp (b₀)))) (l : ℕ) (i : ℤ) :
    IsFiniteTypeLocallyConstant (O) (X₀).smallEtaleTopology (PhasePair.relativeCompactCohomology (O)
      (sp (b₀)) J ((signedPrecisionDiagram ι ψ (weight) (et) (value)).obj (Opposite.op (l+1))) i) := by
  let B := BigEtaleSite.ofSet ({X₀} : Set Scheme.{0})
  have hB : B.Contains (X₀) := BigEtaleSite.contains_ofSet _ (Set.mem_singleton (X₀))
  let V := B.obj (X₀) hB
  let F := signedOrderCompactCohomology (weight) (et) (value) B V (sp (b₀)) J ι ψ l i
  have raw := (data B hB J).1 (X₀) (𝟙 _) l i
  have loc := isFiniteTypeLocallyConstant_congr _ _ ((etaleModuleInverseImageIdIso.{0,0} (Rₙ l) (X₀)).app F) raw
  have res := (Stacks.ModuleSheaf.isFiniteTypeLocallyConstantModuleSheaf_restrictQuotientScalars_iff.{0,0,1,0}
    (X₀).smallEtaleTopology (O) (qI l) F).mpr loc
  let c := (signedPrecision_compactIso ι ψ (weight) (et) (value) B V (sp (b₀)) J l i).symm ≪≫
    (lowerShriekHomologyIsoSingle (O) (sp (b₀)) J i).app _
  exact isFiniteTypeLocallyConstant_congr _ _ c res

end DimensionGrowth.Fourier
