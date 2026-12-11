/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyPrincipal
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptLocallyClosed
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioActualRelativeAnnihilator

/-! The Cartesian square on a spatial principal open over the parameter
torus, its regular fraction and its Kummer unit. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RatioLeray
open BettiIncidenceBaseChange
set_option autoImplicit false
set_option quotPrecheck false
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (D : Poly A n)
local notation "loc" f:arg => Localization.Away f
local notation "j" f:arg => algebraMap _ (loc f)
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)

/-- The actual regular function on the determinant-open surface (or the
whole plane when the denominator is one). -/
def chartFraction (N : Poly A n) : loc D := (j D) N * IsLocalization.Away.invSelf (S:=loc D) D

theorem chartFraction_equation (N : Poly A n) : (j D) D * chartFraction D N = (j D) N := by
  rw [chartFraction,mul_left_comm,IsLocalization.Away.mul_invSelf,mul_one]

/-- Pullback of the affine source to a changed parameter ring. -/
abbrev chartChange (h : A →+* B) := principalChartMap (MvPolynomial.map h) D (MvPolynomial.map h D) rfl

/-- The structure morphism remembers the original scalar parameter. -/
abbrev chartProjection := Spec.algebraMap (Poly A n) (loc D) ≫ Spec.algebraMap A (Poly A n)

theorem chartChange_cartesian (h : A →+* B) :
    IsPullback (sp (chartChange D h)) (chartProjection (MvPolynomial.map h D)) (chartProjection D) (sp h) :=
  (principalChartMap_isPullback (MvPolynomial.map h) D _ rfl).paste_vert
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map h (Fin n))).flip

/-- Cartesian pullback preserves the denominator as the actual Kummer unit
and the numerator divided by it as the actual regular phase. -/
theorem chartChange_fraction (h : A →+* B) (N : Poly A n) :
    chartChange D h ((j D) D) = (j (MvPolynomial.map h D)) (MvPolynomial.map h D) ∧
    chartChange D h (chartFraction D N) = chartFraction (MvPolynomial.map h D) (MvPolynomial.map h N) := by
  refine ⟨principalChartMap_apply _ _ _ rfl _,?_⟩
  let Db := MvPolynomial.map h D
  apply (IsLocalization.Away.algebraMap_isUnit (S:=loc Db) Db).mul_left_cancel
  rw [chartFraction_equation,← principalChartMap_apply (MvPolynomial.map h) D Db rfl D,
    ← map_mul,chartFraction_equation]
  exact principalChartMap_apply _ _ _ rfl _

variable {K : Type} [Field K] (U κ : K) (cover : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U cover
local notation "π" => algebraMap (R) (S)
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : K →+* (R)) F
local notation "v" => (LaurentPolynomial.T 1 : R)
local notation "ρ" => AdjoinRoot.root (Polynomial.X^2-(Polynomial.X-Polynomial.C (ratioTorusCoefficient U cover)))
local notation "shift" => (π) (LaurentPolynomial.C (-κ)) * (ρ)

/-- The binary family is the original affine plane over the torus. -/
theorem binaryPlane_cartesian :
    IsPullback (sp (MvPolynomial.map (σ := Fin 2) (π))) (Spec.algebraMap (S) (Poly (S) 2))
      (Spec.algebraMap (R) (Poly (R) 2)) (Spec.algebraMap (R) (S)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (π) (Fin 2))).flip

/-- The pulled-back binary phase is vC+l−κρ with its original coefficients. -/
theorem binaryPlane_pulledPhase (P : Poly K 2) (l : Vec K 2) :
    MvPolynomial.map (π) (C (v) * (lift P) + (lift (linForm l))) + C (shift) =
      C ((π) (v)) * MvPolynomial.map (π) (lift P) + MvPolynomial.map (π) (lift (linForm l)) + C (shift) := by
  rw [map_add,map_mul,MvPolynomial.map_C]

/-- The determinant-open family on either ratio curve is the Cartesian
pullback of the same open in the original torus family. -/
theorem determinantPencil_cartesian (P : Pencil K 6) :
    let D := lift (pencilPolynomial P).det
    IsPullback (sp (chartChange D (π))) (chartProjection (MvPolynomial.map (π) D))
      (chartProjection D) (Spec.algebraMap (R) (S)) := chartChange_cartesian _ _

/-- The pulled-back numerator, denominator and the extra phase −κρ
give the exact equation on the original determinant-open ratio source. -/
theorem determinantPencil_pulledEquation (P : Pencil K 6) (ν : Vec K 6) (l : Vec K 2) :
    let D := lift (pencilPolynomial P).det
    let N := C (v) * (lift (pencilNumerator P ν l))
    let D' := MvPolynomial.map (π) D
    let N' := MvPolynomial.map (π) N
    let b := algebraMap (Poly (S) 2) (loc D') (C (shift) : Poly (S) 2)
    (j D') D' * (chartChange D (π) (chartFraction D N) + b) = (j D') N' + (j D') D' * b := by
  dsimp only
  rw [mul_add,(chartChange_fraction _ _ _).2,chartFraction_equation]

end DimensionGrowth.RatioLeray
