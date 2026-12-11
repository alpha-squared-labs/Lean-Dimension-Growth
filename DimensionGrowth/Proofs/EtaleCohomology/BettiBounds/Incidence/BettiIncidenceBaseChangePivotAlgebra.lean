/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjectiveSmooth
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceProductCoordinates

/-! The actual ambient standard pivot chart as a polynomial line over the
spatial chart with the nonpivot dual coefficients adjoined. Its projective
hyperplane is evaluation at the solved intercept. -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace DimensionGrowth.BettiIncidenceBaseChange

variable (k : Type) [CommRing k] {n : ℕ} (j : Fin (n+1))
local notation "J" => {i : Fin (n+1) // i ≠ j}
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "S" => MvPolynomial (Option J) k
local notation "A" => MvPolynomial J S
local notation "W" => MvPolynomial (Option J) T
local notation "B" => MvPolynomial J T

/-- Single out the coefficient belonging to a chosen nonleading pivot. -/
def pivotCoefficientIndex : Fin (n+1) ≃ Option J where
  toFun i := if e : i = j then none else some ⟨i,e⟩
  invFun := fun v => v.elim j Subtype.val
  left_inv i := by by_cases e : i = j <;> simp [e]
  right_inv := by
    rintro (_|i)
    · simp
    · simp [i.property]

/-- Affine coordinates of the actual ambient chart, with the varying pivot
coefficient as its last polynomial variable. -/
def ambientPivotEquiv : W ≃+* Polynomial A :=
  ((commAlgEquiv k (Option J) (Fin (n+1))).toRingEquiv.trans
    (renameEquiv S (pivotCoefficientIndex j)).toRingEquiv).trans (optionEquivLeft S J).toRingEquiv

theorem ambientPivotEquiv_spatial (i : Option J) :
    ambientPivotEquiv k j (X i) = Polynomial.C (C (X i)) := by
  simp [ambientPivotEquiv, optionEquivLeft_C]

theorem ambientPivotEquiv_constant (r : k) :
    ambientPivotEquiv k j (C (C r)) = Polynomial.C (C (C r)) := by
  simp [ambientPivotEquiv, optionEquivLeft_C]

theorem ambientPivotEquiv_intercept :
    ambientPivotEquiv k j (C (X j)) = Polynomial.X := by
  simp [ambientPivotEquiv, pivotCoefficientIndex, optionEquivLeft_X_none]

theorem ambientPivotEquiv_parameter (i : J) :
    ambientPivotEquiv k j (C (X i.val)) = Polynomial.C (X i) := by
  simp [ambientPivotEquiv, pivotCoefficientIndex, i.property, optionEquivLeft_X_some]

/-- The ambient chart isomorphism commutes with the spatial projection;
all spatial coordinate functions are pulled back from the base of the
transverse polynomial line. -/
theorem ambientPivotEquiv_overSpatial :
    (ambientPivotEquiv k j).toRingHom.comp (MvPolynomial.map (C : k →+* T)) =
      Polynomial.C.comp (C : S →+* A) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simpa only [RingHom.comp_apply, map_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using ambientPivotEquiv_constant k j r
  · intro i
    simpa only [RingHom.comp_apply, map_X, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using ambientPivotEquiv_spatial k j i

/-- Restriction of the ambient coordinates to the hyperplane chart. -/
def relativePivotCoordinates : W →+* B :=
  eval₂Hom C (fun a => a.elim (projectiveChartIntercept k j) X)

/-- Under the ambient and incidence chart isomorphisms the inclusion is
polynomial evaluation at the solved transverse pivot. -/
theorem ambientPivotEquiv_onHyperplane :
    (Polynomial.evalRingHom (projectiveChartSolvedCoefficient k j)).comp (ambientPivotEquiv k j).toRingHom =
      (projectiveChartInverse k j).comp (relativePivotCoordinates k j) := by
  apply MvPolynomial.ringHom_ext
  · intro p
    apply DFunLike.congr_fun (f := ((Polynomial.evalRingHom (projectiveChartSolvedCoefficient k j)).comp
      (ambientPivotEquiv k j).toRingHom).comp C)
      (g := ((projectiveChartInverse k j).comp (relativePivotCoordinates k j)).comp C)
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ambientPivotEquiv_constant, relativePivotCoordinates, projectiveChartInverse, projectiveChartInverseCoefficients]
    · intro i
      by_cases e : i = j
      · subst i
        simp [ambientPivotEquiv_intercept, relativePivotCoordinates, projectiveChartInverse, projectiveChartInverseCoefficients]
      · have h := ambientPivotEquiv_parameter k j ⟨i,e⟩
        simp [h, relativePivotCoordinates, projectiveChartInverse, projectiveChartInverseCoefficients, e]
  · intro a
    cases a with
    | none => simp [ambientPivotEquiv_spatial, relativePivotCoordinates, projectiveChartInverse_intercept]
    | some a => simp [ambientPivotEquiv_spatial, relativePivotCoordinates, projectiveChartInverse]

end DimensionGrowth.BettiIncidenceBaseChange
