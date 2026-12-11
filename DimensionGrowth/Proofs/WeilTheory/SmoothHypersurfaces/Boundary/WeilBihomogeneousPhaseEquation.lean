/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryCharts

/-! The relative bihomogeneous Artin–Schreier equation on `ℙⁿ × ℙ¹`
over the full coefficient ring. Its chart restrictions give the original
cover and the reciprocal equation at infinity. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.WeilDeformation
variable {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ}

/-- Homogenization over the parameter ring, with first coordinate `z`. -/
def familyNumerator (F : Poly R n) (d : ℕ) : Poly R (n+1) :=
  ∑ j ∈ Finset.range (d+1), X (0 : Fin (n+1))^(d-j) * rename Fin.succ (homogeneousComponent j F)

theorem familyNumerator_homogeneous (F : Poly R n) (d : ℕ) : (familyNumerator F d).IsHomogeneous d := by
  apply (homogeneousSubmodule (Fin (n+1)) R d).sum_mem
  intro j hj
  have h := (isHomogeneous_X_pow (R := R) (0 : Fin (n+1)) (d-j)).mul
    (IsHomogeneous.rename_isHomogeneous (f := Fin.succ) (homogeneousComponent_mem j F))
  rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at h

theorem familyNumerator_map (φ : R →+* R') (F : Poly R n) (d : ℕ) :
    map φ (familyNumerator F d) = familyNumerator (map φ F) d := by
  simp only [familyNumerator,map_sum,map_mul,map_pow,map_X,map_rename,boundary_map_homogeneousComponent]

/-- Homogenize the original affine equation over the coefficient ring.
The projective-line coordinates are `[w:y]`, with `y/w` the affine root. -/
def biprojectivePhaseEquation (F : Poly R n) (d q : ℕ) : Poly (Poly R (n+1)) 2 :=
  C ((X 0 : Poly R (n+1))^d) * ((X 1)^(q+1)-X 1*(X 0)^q) - C (familyNumerator F d)*(X 0)^(q+1)

theorem biprojectivePhaseEquation_homogeneous (F : Poly R n) (d q : ℕ) :
    (biprojectivePhaseEquation F d q).IsHomogeneous (q+1) := by
  have h : ((X 1 : Poly (Poly R (n+1)) 2)*(X 0)^q).IsHomogeneous (q+1) := by
    simpa only [Nat.add_comm 1 q] using (isHomogeneous_X (Poly R (n+1)) (1 : Fin 2)).mul (isHomogeneous_X_pow 0 q)
  exact (((isHomogeneous_X_pow 1 (q+1)).sub h).C_mul _).sub ((isHomogeneous_X_pow 0 (q+1)).C_mul _)

/-- Specializing polynomial parameters, before or after closing the
affine equation, gives the same biform. -/
theorem biprojectivePhaseEquation_map (φ : R →+* R') (F : Poly R n) (d q : ℕ) :
    map (map φ) (biprojectivePhaseEquation F d q) = biprojectivePhaseEquation (map φ F) d q := by
  simp [biprojectivePhaseEquation,familyNumerator_map]

/-- Both affine charts in the `y`-line, including all points of the
reciprocal chart `y=1`, without dividing by either boundary coordinate. -/
theorem biprojectivePhaseEquation_charts {K : Type} [Field K] (F : Poly K n) (d q : ℕ)
    (deg : F.totalDegree ≤ d) (z w y : K) (x : Vec K n) :
    eval₂ (eval (Fin.cons 1 x)) ![1,y] (biprojectivePhaseEquation F d q) = y^(q+1)-y-eval x F ∧
    eval₂ (eval (Fin.cons z x)) ![w,1] (biprojectivePhaseEquation F d q) =
      z^d*(1-w^q)-eval (Fin.cons z x) (homogenized F d)*w^(q+1) := by
  change eval₂ _ _ (C _ * _ - C (homogenized F d)*_) = _ ∧ eval₂ _ _ (C _ * _ - C (homogenized F d)*_) = _
  simp [eval₂_sub,eval₂_mul,eval₂_pow,homogenized_atOne F deg]

/-- The universal biprojective equation specializes to the exact equation
of any polynomial parameter, including geometric parameter points. -/
theorem specialize_biprojectivePhaseEquation (k : Type) [Field k] {K : Type}
    [Field K] [Algebra k K] (n d q : ℕ) (F : Poly K n) (deg : F.totalDegree ≤ d) :
    map (map (coefficients k n d F).toRingHom) (biprojectivePhaseEquation (universalPhase k n d) d q) =
      biprojectivePhaseEquation F d q := by
  rw [biprojectivePhaseEquation_map,specialize_universalPhase k n d F deg]

end DimensionGrowth.WeilDeformation
