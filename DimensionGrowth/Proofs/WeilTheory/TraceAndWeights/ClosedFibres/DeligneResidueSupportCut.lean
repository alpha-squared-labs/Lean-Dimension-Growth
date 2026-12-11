/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneChartSelectorBaseChange
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerUnitChart

/-! On the actual reduced closure of a parameter fibre the shared geometric
cut is the pullback of an explicitly given arithmetic cut, naturally on
integral sheaves and their transition maps. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Deligne
open EtaleCompactSections FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "kₜ" => parameterResidueField t
local notation "S" => A.domain t
local notation "geomIdeal" => vanishingIdeal Ω (S)
local notation "groundIdeal" => residueClosureIdeal A t
local notation "coeffHom" => MvPolynomial.map (σ := Fin n) (algebraMap (kₜ) Ω)
local notation "Z" => Spec (.of (fourierComponentRing (S)))
local notation "Z₀" => Spec (.of (Poly (kₜ) n ⧸ groundIdeal))
local notation "groundChart" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (groundIdeal)))
local notation "Λ" => Integral k
local notation "ModΛ" => ModuleCat.{0} (Λ)

def residueClosureProjection : (Z) ⟶ (Z₀) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I := groundIdeal) (geomIdeal) (coeffHom) (by unfold residueClosureIdeal; exact le_rfl)))

omit [Fintype k] in
theorem residueClosureProjection_square : residueClosureProjection A t ≫ (groundChart) =
    supportChartMap (S) (𝟙 (Z)) ≫ Spec.map (CommRingCat.ofHom (coeffHom)) := by
  simp only [residueClosureProjection,supportChartMap,Category.id_comp,← Spec.map_comp]
  rfl

/-- The relative sheaf functor over the actual parameter residue field. -/
def residueClosureSelector (A : Phase k m n) (t : Vec (Alg k) m) (R : Type) [CommRing R] :=
  let chart : Spec (.of (Poly (parameterResidueField t) n ⧸ residueClosureIdeal A t)) ⟶ Spec (.of (Poly (parameterResidueField t) n)) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (residueClosureIdeal A t)))
  ((canonicalSupportCut (parameterResidueField t) (A.domain t) (n+1)).pull chart).selector R

omit [Fintype k] in
theorem residueSupport_stable (desc : A.definedOver) (σ : Ω ≃ₐ[kₜ] Ω) (x : Vec Ω n) :
    extendVec σ.toRingHom x ∈ (S) ↔ x ∈ (S) := by
  have fixed : extendVec (σ.restrictScalars k).toRingHom t = t := funext fun i ↦ σ.commutes (residueParameter t i)
  have h := desc (σ.restrictScalars k) t x
  rw [fixed] at h
  exact h.1

/-- A single arithmetic selector supplies the cut on every geometric
open of the closure, including the full chart and the Kummer unit chart. -/
def residueChartCutComparison (desc : A.definedOver) {b : ℕ} (cx : complexity (S) b)
    {v : Vec Ω n → Ω} (M : ConstructiblePhaseModel (k := k) (S) v)
    {Y : Scheme.{0}} (π : Y ⟶ (Z)) [IsOpenImmersion π] (R : Type) [CommRing R] :
    residueClosureSelector A t R ⋙ arithmeticPullback (π ≫ residueClosureProjection A t) (ModuleCat.{0} R) ≅
      arithmeticPullback (π ≫ residueClosureProjection A t) (ModuleCat.{0} R) ⋙ M.phaseChartSelector (R := R) π := by
  let : IsAlgClosure (kₜ) Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) (kₜ)⟩
  rw [M.phaseChartSelector_eq (R := R) π cx]
  unfold residueClosureSelector
  refine chartSelectorBaseChange (E := parameterResidueField t) (K := Alg k) (n := n) (X := (Z₀)) (Y := Y) (S) (residueSupport_stable A t desc) (groundChart) π (π ≫ residueClosureProjection A t) ?_ R
  rw [Category.assoc,residueClosureProjection_square]
  simp only [supportChartMap,Category.id_comp,Category.assoc]

/-- Descent of the additive cut in the rank definition without assumptions
on closedness, affineness of the support, or fibre dimension. -/
def residueClosureCutComparison (desc : A.definedOver) {b : ℕ} (cx : complexity (S) b)
    {v : Vec Ω n → Ω} (M : ConstructiblePhaseModel (k := k) (S) v) :
    residueClosureSelector A t (Λ) ⋙ arithmeticPullback (residueClosureProjection A t) (ModΛ) ≅
      arithmeticPullback (residueClosureProjection A t) (ModΛ) ⋙ M.cut := by
  let : IsAlgClosure (kₜ) Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) (kₜ)⟩
  change _ ≅ _ ⋙ M.phaseChartSelector (R := Λ) (𝟙 (Z))
  rw [M.phaseChartSelector_eq (R := Λ) (𝟙 (Z)) cx]
  unfold residueClosureSelector
  exact chartSelectorBaseChange (E := parameterResidueField t) (K := Alg k) (n := n) (X := (Z₀)) (Y := (Z))
    (S) (residueSupport_stable A t desc) (groundChart) (𝟙 (Z)) (residueClosureProjection A t) (residueClosureProjection_square A t) (Λ)

/-- The same arithmetic cut also descends the selector in the signed rank. -/
def residueUnitChartCutComparison (desc : A.definedOver) {b : ℕ} (cx : complexity (S) b)
    {u : Vec Ω n → Ω} (U : ConstructiblePhaseModel (k := k) (S) u) :
    let π := Spec.algebraMap (fourierComponentRing (S)) U.unitChart
    residueClosureSelector A t (Λ) ⋙ arithmeticPullback (π ≫ residueClosureProjection A t) (ModΛ) ≅
      arithmeticPullback (π ≫ residueClosureProjection A t) (ModΛ) ⋙ U.unitChartCut :=
  residueChartCutComparison A t desc cx U _ (Λ)

end DimensionGrowth.Deligne
