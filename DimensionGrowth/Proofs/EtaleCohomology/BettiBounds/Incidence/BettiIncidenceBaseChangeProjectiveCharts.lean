/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChange

/-! Coordinate ring of the projection from the universal hyperplane to the
spatial projective space on its `j`-th chart. Solving for the varying `j`-th
coefficient exhibits a polynomial algebra on the other coefficients. -/

@[expose] public noncomputable section

open MvPolynomial

namespace DimensionGrowth.BettiIncidenceBaseChange

variable (k : Type) [CommRing k] {m : ℕ} (j : Fin m)
local notation "J" => {i : Fin m // i ≠ j}
local notation "A" => MvPolynomial (Option J) k
local notation "T" => MvPolynomial (Fin m) k
local notation "B" => MvPolynomial J T
local notation "S" => MvPolynomial J A

/-- The affine coordinate at the omitted first spatial coordinate. -/
def projectiveChartIntercept : B :=
  -C (X j) - ∑ i : J, C (X i.val) * X i

/-- Pullback of the spatial affine coordinates along the projective
incidence projection on a chart where the `j`-th coordinate equals one. -/
def projectiveChartMap : A →+* B :=
  eval₂Hom (C.comp C) (fun i => i.elim (projectiveChartIntercept k j) X)

def projectiveChartForward : S →+* B :=
  eval₂Hom (projectiveChartMap k j) (fun i => C (X i.val))

def projectiveChartSolvedCoefficient : S :=
  -C (X none) - ∑ i : J, X i * C (X (some i))

def projectiveChartInverseCoefficients : T →+* S :=
  eval₂Hom (C.comp C) (fun i => if e : i = j then projectiveChartSolvedCoefficient k j else X ⟨i, e⟩)

def projectiveChartInverse : B →+* S :=
  eval₂Hom (projectiveChartInverseCoefficients k j) (fun i => C (X (some i)))

theorem projectiveChartForward_solved : projectiveChartForward k j (projectiveChartSolvedCoefficient k j) = C (X j) := by
  simp [projectiveChartSolvedCoefficient, projectiveChartForward, projectiveChartMap, projectiveChartIntercept]

theorem projectiveChartInverse_intercept : projectiveChartInverse k j (projectiveChartIntercept k j) = C (X none) := by
  have h (i : J) : i.val ≠ j := i.property
  simp [projectiveChartIntercept, projectiveChartInverse, projectiveChartInverseCoefficients, projectiveChartSolvedCoefficient, h]

/-- The incidence chart is an affine space over the spatial chart, with
the coefficients except `j` as its independent parameters. -/
def projectiveChartEquiv : S ≃+* B := by
  refine RingEquiv.ofRingHom (projectiveChartForward k j) (projectiveChartInverse k j) ?_ ?_
  · apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, projectiveChartInverse, eval₂Hom_C, RingHom.id_apply]
      apply DFunLike.congr_fun (f := (projectiveChartForward k j).comp (projectiveChartInverseCoefficients k j)) (g := C)
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [projectiveChartForward, projectiveChartInverseCoefficients, projectiveChartMap]
      · intro i
        by_cases e : i = j
        · subst i
          simpa [projectiveChartInverseCoefficients] using projectiveChartForward_solved k j
        · simp [projectiveChartForward, projectiveChartInverseCoefficients, e]
    · intro i
      simp [projectiveChartInverse, projectiveChartForward, projectiveChartMap]
  · apply MvPolynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply, projectiveChartForward, eval₂Hom_C, RingHom.id_apply]
      apply DFunLike.congr_fun (f := (projectiveChartInverse k j).comp (projectiveChartMap k j)) (g := C)
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [projectiveChartInverse, projectiveChartInverseCoefficients, projectiveChartMap]
      · intro i
        cases i with
        | none => simpa [projectiveChartMap] using projectiveChartInverse_intercept k j
        | some i => simp [projectiveChartMap, projectiveChartInverse]
    · intro i
      simp [projectiveChartInverse, projectiveChartInverseCoefficients, projectiveChartForward, i.property]

/-- Smoothness of the spatial projection on the chart, including along the
locus of zero values of any of the other coefficients. -/
theorem projectiveChartMap_smooth : RingHom.Smooth (projectiveChartMap k j) := by
  have h : (projectiveChartEquiv k j).toRingHom.comp (C : A →+* S) = projectiveChartMap k j := by
    exact RingHom.ext (fun p => eval₂Hom_C (projectiveChartMap k j) (fun i : J => C (X i.val)) p)
  rw [← h]
  apply RingHom.Smooth.comp _ (RingHom.Smooth.of_bijective (projectiveChartEquiv k j).bijective)
  exact RingHom.smooth_algebraMap.mpr inferInstance

end DimensionGrowth.BettiIncidenceBaseChange
