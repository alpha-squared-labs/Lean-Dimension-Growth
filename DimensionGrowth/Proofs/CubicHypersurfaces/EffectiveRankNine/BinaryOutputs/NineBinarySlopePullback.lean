/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.IrreducibleLinearSection
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import TauCeti.Algebra.MvPolynomial.Units
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A residual equation may first be obtained in a six-coordinate model.
Its pullback to the eleven coordinates of the original slope hyperplane
retains geometric integrality. -/

public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

/-- Adjoining arbitrary linear vertex directions to a geometrically
integral homogeneous equation preserves its degree and integrality,
independently of the coefficients of the surjective linear map. -/
theorem surjectivePullback_geoForm {K : Type} [Field K] {n m d : ℕ} (L : Vec K n →ₗ[K] Vec K m)
    (onto : Function.Surjective L) {P : Poly K m} (geo : geoForm d P) : geoForm d (linearPullback L P) := by
  refine ⟨homogeneous_linearPullback _ geo.1,?_⟩
  let k := Alg K
  let E := (L.toMatrix'.map (algebraMap K k)).mulVecLin
  have sur : Function.Surjective E := geometricQuotient_surjective L onto
  obtain ⟨J,right⟩ := E.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have retract : linearPullback J (linearPullback E (geometric P))=geometric P := MvPolynomial.funext (fun x ↦ by
    rw [eval_linearPullback,eval_linearPullback,show E (J x)=x from DFunLike.congr_fun right x])
  change Irreducible (map (algebraMap K k) (linearPullback L P))
  rw [linearPullback_baseChange]
  exact irreducible_of_full_degree_section J (homogeneous_linearPullback E (geo.1.map _)) (retract ▸ geo.2)

end DimensionGrowth
