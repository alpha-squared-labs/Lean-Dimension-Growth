/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! A generic Hessian rank defect cannot disappear on reduction of an
integral equation. This holds for every residue characteristic. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

/-- If all r-minors of the Hessian vanish over one infinite field into
which the coefficient ring embeds, they vanish after every specialization.
The characteristic-zero exclusion therefore needs no prime avoidance. -/
theorem hessianRankDefect_specializes {R k l : Type} [CommRing R] [Field k] [Infinite k] [Field l]
    {n m : ℕ} (F : Poly R n) (φ : R →+* k) (inj : Function.Injective φ) (ψ : R →+* l)
    (defect : ∀ x : Vec k n,(hessian (map φ F) x).rank<m) (y : Vec l n) :
    (hessian (map ψ F) y).rank<m := by
  by_contra! high
  obtain ⟨a,b,nonzero⟩ := (flagFrame_rank_iff_minor _ _).mp high
  let A : Mat (Poly R n) m := Matrix.of (fun i j ↦ pderiv (a i) (pderiv (b j) F))
  have value {L : Type} [Field L] (ρ : R →+* L) (z : Vec L n) :
      eval z (map ρ A.det)=((hessian (map ρ F) z).submatrix a b).det := by
    rw [(map ρ).map_det,(eval z).map_det]
    apply congrArg Matrix.det
    ext i j
    simp [A,hessian,pderiv_map]
  have zero : map φ A.det=0 := MvPolynomial.funext (fun x ↦ by
    rw [value,map_zero]
    by_contra ne
    exact (defect x).not_ge ((flagFrame_rank_iff_minor _ _).mpr ⟨a,b,ne⟩))
  have integral : A.det=0 := (map_injective _ inj) (zero.trans (map_zero _).symm)
  exact nonzero ((value ψ y).symm.trans (by rw [integral,map_zero,map_zero]))

end DimensionGrowth
