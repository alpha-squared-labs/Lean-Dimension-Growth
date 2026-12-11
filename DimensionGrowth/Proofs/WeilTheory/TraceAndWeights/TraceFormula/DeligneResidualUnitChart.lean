/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueCoefficientTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphWeightedTower

import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions

/-! The arithmetic quadratic unit chart and its integral selector,
over the parameter residue field of the original phase. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Deligne
open EtaleCompactSections FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "kₜ" => parameterResidueField t
local notation "S" => A.domain t
local notation "I₀" => residueClosureIdeal A t
local notation "Q₀" => Poly (kₜ) n ⧸ I₀
local notation "Q₁" => fourierComponentRing (S)
local notation "groundClass" => Ideal.Quotient.mk (I₀)
local notation "φ" => residueClosureRingMap A t
variable {u : Vec (Alg k) n → Alg k} (U : ConstructiblePhaseModel (k := k) (A.domain t) u)
variable (Q : Poly (parameterResidueField t) n) (eqQ : residueClosureRingMap A t (Ideal.Quotient.mk (residueClosureIdeal A t) Q) = U.phase)
local notation "q" => (groundClass) Q
local notation "B₀" => Localization.Away (q)
local notation "B₁" => U.unitChart
local notation "loc₀" => @algebraMap (Q₀) (B₀) (Ideal.Quotient.commSemiring (I₀)) inferInstance inferInstance
local notation "loc₁" => algebraMap (Q₁) (B₁)

def residualUnitMap : (B₀) →+* (B₁) :=
  IsLocalization.Away.lift (q) (g := (loc₁).comp (φ)) (by
    change IsUnit ((loc₁) ((φ) (q)))
    rw [eqQ]
    exact IsLocalization.Away.algebraMap_isUnit _)

omit [Fintype k] in
/-- The map of localizations extends the original map of quotient rings. -/
theorem residualUnitMap_comp :
    (residualUnitMap A t U Q eqQ).comp (loc₀) = (loc₁).comp (φ) := by
  unfold residualUnitMap
  exact IsLocalization.Away.lift_comp (q) _

omit [Fintype k] in
theorem residualUnitMap_class (r : Q₀) :
    residualUnitMap A t U Q eqQ ((loc₀) r) = (loc₁) ((φ) r) :=
  DFunLike.congr_fun (residualUnitMap_comp A t U Q eqQ) r

omit [Fintype k] in
theorem residualUnitMap_square :
    Spec.map (CommRingCat.ofHom (residualUnitMap A t U Q eqQ)) ≫ Spec.algebraMap (Q₀) (B₀) =
      Spec.algebraMap (Q₁) (B₁) ≫ residueClosureProjection A t := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (residualUnitMap_comp A t U Q eqQ))

def residualUnitCut (R : Type) [CommRing R] :=
  let a₀ := Spec.algebraMap (Q₀) (B₀) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I₀)))
  ((canonicalSupportCut (kₜ) (S) (n+1)).pull a₀).selector R

/-- The unit chart over the residue field is the domain for both the
signed coefficient and the prescribed support cut. -/
def residualUnitCutComparison (desc : A.definedOver) {b : ℕ} (cx : complexity (S) b) :
    let f := Spec.map (CommRingCat.ofHom (residualUnitMap A t U Q eqQ))
    residualUnitCut A t Q (Integral k) ⋙ arithmeticPullback f (ModuleCat.{0} (Integral k)) ≅
      arithmeticPullback f (ModuleCat.{0} (Integral k)) ⋙ U.unitChartCut := by
  let : IsAlgClosure (kₜ) Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) (kₜ)⟩
  dsimp only
  change _ ≅ _ ⋙ U.phaseChartSelector (R := Integral k) (Spec.algebraMap (Q₁) (B₁))
  rw [U.phaseChartSelector_eq (R := Integral k) _ cx]
  unfold residualUnitCut
  refine chartSelectorBaseChange (E := parameterResidueField t) (K := Alg k) (n := n)
    (X := Spec (.of (B₀))) (Y := Spec (.of (B₁))) (S) (residueSupport_stable A t desc)
    (Spec.algebraMap (Q₀) (B₀) ≫ _) (Spec.algebraMap (Q₁) (B₁)) _ ?_ (Integral k)
  rw [← Category.assoc,residualUnitMap_square,Category.assoc,residueClosureProjection_square]
  simp only [supportChartMap,Category.id_comp,Category.assoc]

end DimensionGrowth.Deligne
