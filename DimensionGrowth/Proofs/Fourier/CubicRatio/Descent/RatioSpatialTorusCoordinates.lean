/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantGraphLocalization
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryLineCoordinates
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptRelativeCompact

/-! The direct coordinate formulas of the original graph models are the
pullbacks of the unshifted torus phases plus the actual term −κρ. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.RatioLeray
open RatioChart BettiIncidenceBaseChange CubicRatio
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

variable {K : Type} [Field K] (U : K) (c : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "σ" => algebraMap (R) (S)
local notation "λ₀" => (LaurentPolynomial.T 1 : R)
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : K →+* (R)) F
local notation "pull" F:arg => MvPolynomial.map (σ) F

theorem torusPolynomial_pull {n : ℕ} (F : Poly K n) :
    (pull (lift F)) = MvPolynomial.map (algebraMap K (S)) F := by
  rw [MvPolynomial.map_map]
  exact congrArg (fun f : K →+* (S) ↦ MvPolynomial.map f F)
    (IsScalarTower.algebraMap_eq K (R) (S)).symm

theorem torusShiftCoeff (κ : K) : (σ) (LaurentPolynomial.C (-κ)) * rho U c =
    algebraMap K (S) (-κ) * rho U c := by
  rw [IsScalarTower.algebraMap_apply K (R) (S)]
  rfl

section Binary
variable (Q : Poly K 2) (w : Vec K 3)
local notation "S₂" => ratioTorusSource U false
local notation "π₂" => algebraMap (R) (S₂)
local notation "B₂" => Poly (S₂) 2
local notation "r₀" => C (λ₀) * (lift Q) + (C (LaurentPolynomial.C (w 0))*X 0 + C (LaurentPolynomial.C (w 1))*X 1 : Poly (R) 2)

/-- The torus scalar and both independent spatial frequencies in the exact
public binary graph pull back before the ratio-coordinate shift. -/
theorem binaryTorusCoordinates : MvPolynomial.map (π₂) (r₀) +
    algebraMap (S₂) (B₂) ((π₂) (LaurentPolynomial.C (-w 2))*rho U false) = binaryLinePhase U Q w := by
  rw [binaryLinePhase,map_add,map_mul,map_add,map_mul,map_mul,MvPolynomial.map_C,MvPolynomial.map_C,
    MvPolynomial.map_C,MvPolynomial.map_X,MvPolynomial.map_X,torusPolynomial_pull,
    torusShiftCoeff,MvPolynomial.algebraMap_eq,map_mul]
  have s (t : K) : C ((π₂) (LaurentPolynomial.C t)) = algebraMap K (B₂) t := by
    rw [IsScalarTower.algebraMap_apply K (S₂) (B₂),IsScalarTower.algebraMap_apply K (R) (S₂)]
    rfl
  have neg : (C (algebraMap K (S₂) (-w 2)) : B₂) = -algebraMap K (B₂) (w 2) := by
    rw [map_neg,map_neg,IsScalarTower.algebraMap_apply K (S₂) (B₂)]
    rfl
  rw [s,s,neg]
  change C (lambda U false : S₂) * _ + _ + _ = _
  ring

end Binary

variable (P : Pencil K 6) (ν : Vec K 6) (l : Vec K 2) (κ : K)
local notation "d₀" => lift (pencilPolynomial P).det
local notation "d₁" => MvPolynomial.map (algebraMap K (S)) (pencilPolynomial P).det
local notation "A₀" => Localization.Away (d₀)
local notation "A₁" => Localization.Away (d₁)
local notation "j₀" => algebraMap (Poly (R) 2) (A₀)
local notation "j₁" => algebraMap (Poly (S) 2) (A₁)
local notation "sp" t:arg => Spec.map (CommRingCat.ofHom t)

/-- The map into the direct localization used by the public rank. -/
def determinantTorusChange : (A₀) →+* (A₁) :=
  principalChartMap (MvPolynomial.map (σ)) (d₀) (d₁) (torusPolynomial_pull U c _)

local notation "h" => determinantTorusChange U c P

theorem determinantTorusChange_cartesian : IsPullback (sp (h)) (Spec.algebraMap (S) (A₁))
    (determinantTorusProjection P) (Spec.algebraMap (R) (S)) := by
  rw [←chartProjection_eq (d₁)]
  exact (principalChartMap_isPullback (MvPolynomial.map (σ)) (d₀) (d₁) (torusPolynomial_pull U c _)).paste_vert
    (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (σ) (Fin 2))).flip

/-- The signed phase over the direct determinant chart is exactly the
base change of its torus numerator and determinant and the term −κρ. -/
theorem determinantTorusChange_coefficients :
    (h) ((j₀) (d₀)) = (j₁) (d₁) ∧
    (h) (chartFraction (d₀) (C (λ₀) * (lift (pencilNumerator P ν l)))) +
      algebraMap (S) (A₁) ((σ) (LaurentPolynomial.C (-κ))*rho U c) =
    chartFraction (d₁) (C (lambda U c : S) * MvPolynomial.map (algebraMap K (S)) (pencilNumerator P ν l)) +
      (j₁) (C (algebraMap K (S) (-κ) * rho U c)) := by
  have mk (F : Poly (R) 2) : (h) ((j₀) F) = (j₁) (pull F) := principalChartMap_apply _ _ _ _ _
  have hd := (mk (d₀)).trans (congrArg (j₁) (torusPolynomial_pull U c _))
  refine ⟨hd,congrArg₂ (·+·) ?_ ?_⟩
  · have unit : IsUnit ((j₁) (d₁)) := IsLocalization.Away.algebraMap_isUnit (d₁)
    apply unit.mul_left_cancel
    rw [←hd,←map_mul,chartFraction_equation,mk,hd,chartFraction_equation,map_mul,MvPolynomial.map_C,torusPolynomial_pull]
    rfl
  · rw [torusShiftCoeff,IsScalarTower.algebraMap_apply (S) (Poly (S) 2) (A₁)]
    rfl

end DimensionGrowth.RatioLeray
