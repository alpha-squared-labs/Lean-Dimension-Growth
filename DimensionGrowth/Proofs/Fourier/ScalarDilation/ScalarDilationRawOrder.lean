/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationRawCell
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalMaskOrderRows
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuotientScalarsLocallyConstant

/-! The single-step compact cohomology over the common character order on
each actual pushout cell, at every positive precision. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {k K : Type} [Field k] [Fintype k] [Field K] {b p n : ℕ}
    (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) (θ : IntegralPatternRing (p+n+2) b s →+* K)
    (Q : PrimeSpectrum (Poly K p)) {S : Type} [CommRing S] [Algebra k S]
    (β : (Poly K p ⧸ Q.asIdeal) →+* S) (c : Sˣ)
local notation "α" => β.comp ((Ideal.Quotient.mk Q.asIdeal).comp (MvPolynomial.map θ))
local notation "wgt" => integralSignedGraphWeightIndex p n
local notation "X₀" => Spec (.of S)
local notation "raw" => scaledRawCellRing s a (α)
local notation "g" => scaledRawCellLine s a (α)
local notation "t" => scaledRawCellInclusion s a (α)
local notation "base" => (g).comp (Polynomial.C : S →+* Polynomial S)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "weight" => (t) (integralSignedCellCoordinate s (p+n+2) a (wgt) (wgt))
local notation "value" => (g) (Polynomial.C (c:S)*Polynomial.X)
local notation "et" => (cover_finiteEtale (weight) ((integralSignedCell_units s (p+n+2) a (wgt)).2.map (t))
  (by simpa only [map_ofNat] using (integralSignedCell_units s (p+n+2) a (wgt)).1.map (t))).1
variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Rₙ" l:arg => characterOrderLevel ι ψ ((l:ℕ)+1)
local notation "qI" l:arg => (Ideal.span ({(2:O)} : Set (O)))^((l:ℕ)+1)

/-- The algebra structure used for the arithmetic coefficient is the one
induced by the parameter projection of this specific cell. -/
abbrev scaledRawCellAlgebra {R : Type} [CommRing R] [Algebra k R]
    (h : Poly (IntegralPatternRing (p+n+2) b s) p →+* R) : Algebra k (scaledRawCellRing s a h) :=
  ((scaledRawCellLine s a h).comp (algebraMap k (Polynomial R))).toAlgebra

/-- Passing to the fixed order retains finite-type lissity of the raw
cell's signed compact rows, for all compactifications and positive precisions. -/
theorem scaledRawCell_orderRows (localOn : scaledOriginalCellLisse (k:=k) s a θ Q β c)
    (odd : ringChar k ≠ 2) [Nontrivial (raw)] (J : CompactificationOf (Over.mk (sp (base)))) (l : ℕ) (i : ℤ) :
    letI := scaledRawCellAlgebra (k:=k) s a (α)
    IsFiniteTypeLocallyConstant (O) (X₀).smallEtaleTopology
      (PhasePair.relativeCompactCohomology (O) (sp (base)) J
        ((signedPrecisionDiagram ι ψ (weight) (et) (value)).obj (Opposite.op (l+1))) i) := by
  let := scaledRawCellAlgebra (k:=k) s a (α)
  let g₀ : Polynomial S →ₐ[k] (raw) := { (g) with commutes' := fun _ ↦ rfl }
  let π := (sp g₀.toRingHom) ≫ Spec.algebraMap S (Polynomial S)
  have eq : sp (base) = π := by dsimp only [π]; rw [Spec.algebraMap,← Spec.map_comp]; rfl
  revert J
  rw [eq]
  intro J
  let B := BigEtaleSite.ofSet ({X₀} : Set Scheme.{0})
  have hB : B.Contains (X₀) := BigEtaleSite.contains_ofSet _ (Set.mem_singleton (X₀))
  let V := B.obj (X₀) hB
  let F := signedOrderCompactCohomology (weight) (et) (value) B V π J ι ψ l i
  have sq := scaledRawCell_phaseSquare s a (α)
  rw [scaledParameterLineMap_eq s θ Q β] at sq
  have rawRow := scaledCell_allPrecisions s a θ Q β c localOn (t) g₀ J B hB ι ψ odd sq (𝟙 (X₀)) l i
  have loc := isFiniteTypeLocallyConstant_congr _ _ ((etaleModuleInverseImageIdIso.{0,0} (Rₙ l) (X₀)).app F) rawRow
  have res := (Stacks.ModuleSheaf.isFiniteTypeLocallyConstantModuleSheaf_restrictQuotientScalars_iff.{0,0,1,0}
    (X₀).smallEtaleTopology (O) (qI l) F).mpr loc
  let cmp := (signedPrecision_compactIso ι ψ (weight) (et) (value) B V π J l i).symm ≪≫
    (lowerShriekHomologyIsoSingle (O) π J i).app _
  exact isFiniteTypeLocallyConstant_congr _ _ cmp res
end DimensionGrowth.Fourier
