/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedGraphFibreLabels
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel
import all DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel

/-! Labels and parameter coordinates on the principal open of the original
parameter component, for the relative signed graph in its two extra coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph BettiIncidenceBaseChange Deligne FiniteParameterChart
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {p n : ℕ}
local notation "Ω" => Alg k
variable (I : Ideal (Poly (Alg k) p)) (D : Poly (Alg k) p)
local notation "P₀" => Poly Ω p
local notation "Q₀" => (P₀) ⧸ I
local notation "S₀" => Localization.Away (Ideal.Quotient.mk I D)
local notation "U₀" => points I D
local notation "v₀" => ((0 : Fin 2).natAdd n)
local notation "v₁" => ((1 : Fin 2).natAdd n)
local notation "chart" => markedChartRing (S₀) (v₁)
local notation "coord" i:arg => algebraMap (Poly (S₀) (n+2)) (chart) (X i)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- The original parameter coordinates give a point of the localized quotient
as an algebra homomorphism over the coefficient field. -/
def selectedParameterEvaluation (z : U₀) : (S₀) →ₐ[k] Ω := by
  let e := evaluation I D z
  refine { e with commutes' := fun a ↦ ?_ }
  change evaluation I D z ((algebraMap (Q₀) (S₀)) (Ideal.Quotient.mk I (C (algebraMap k Ω a)))) = _
  rw [FiniteParameterChart.evaluation,IsLocalization.Away.lift_eq]
  exact eval_C _

/-- The immersed parameter open and every graph point in the true cartesian
fibre provide the parameter and support fields for selected compact lissity. -/
theorem selectedGraphParameter_labels (A : Phase k p n) {b : ℕ} (size : A.bounded b)
    (T : OpenClosedCut (Spec (.of (Poly (S₀) (n+2)))))
    (cut : ∀ z : U₀, T.pull (sp (MvPolynomial.map (σ:=Fin (n+2)) (evaluation I D z))) =
      canonicalSupportCut Ω (graph (A.domain z.val) (A.value z.val) (A.unit z.val)) ((n+2)+1)) :
    IsImmersion (inclusion I D) ∧
    (∀ z : U₀, (sp (evaluation I D z)) ≫ inclusion I D = sp (eval z.val)) ∧
    (∀ z : Vec Ω p, ∀ t : Spec (.of Ω) ⟶ Spec (.of (S₀)), t ≫ inclusion I D = sp (eval z) → z ∈ U₀) ∧
    ∀ z : U₀, OriginalSignedFibreLabel (coord (v₀)) (coord (v₁)) (T.pull (markedChartOpen (S₀) (v₁)))
      A z.val (markedChartStructure (S₀) (v₁)) (sp (evaluation I D z)) := by
  exact ⟨FiniteParameterChart.immersion I D,FiniteParameterChart.coordinates I D,
    FiniteParameterChart.image I D,fun z ↦ selectedGraphFibre_labels A z.val size (selectedParameterEvaluation I D z) T (cut z)⟩

end DimensionGrowth.Fourier
