/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverCoefficientRange
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! A single partial derivative puts the singular locus back into a projective
cover. The degree it costs is fixed before the height ball and the equation. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def smoothProjectiveCovering {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (T u : ℝ) : Prop :=
  ∃ (m : ℕ) (G : Poly K n), m ≤ u ∧ G.IsHomogeneous m ∧ ¬ F ∣ G ∧
    atHeight {p ∈ hypersurface F | p.rep ∉ singularCone F} T ⊆ hypersurface G

/-- Multiplication by one nonzero first partial enlarges a smooth-point
cover of a characteristic-zero hypersurface to its full original height ball. -/
theorem projectiveCover_attachSingular {K : Type} [Field K] [NumberField K] {n δ : ℕ}
    (F : Poly K n) (form : geoForm δ F) (positive : 1 ≤ δ) {T u : ℝ}
    (cover : smoothProjectiveCovering F T u) : covering F T (u+(δ-1:ℕ)) := by
  have irr := form.irreducible
  have deg := form.1.totalDegree irr.ne_zero
  obtain ⟨i,nonzero⟩ : ∃ i, pderiv i F ≠ 0 := by
    by_contra! vanish
    obtain ⟨c,eq⟩ := forall_pderiv_eq_zero_iff.mp vanish
    simp [eq] at deg
    omega
  have derivHom : (pderiv i F).IsHomogeneous (δ-1) := form.1.pderiv
  have proper : ¬ F ∣ pderiv i F := by
    intro dvd
    have bound := totalDegree_le_of_dvd_of_isDomain dvd nonzero
    rw [deg,derivHom.totalDegree nonzero] at bound
    omega
  obtain ⟨m,G,size,hom,independent,points⟩ := cover
  refine ⟨m+(δ-1),G*pderiv i F,?_,hom.mul derivHom,fun h ↦ (irr.prime.dvd_or_dvd h).elim independent proper,?_⟩
  · push_cast
    exact add_le_add size le_rfl
  intro p hp
  change eval p.rep (G*pderiv i F)=0
  rw [map_mul]
  by_cases singular : p.rep ∈ singularCone F
  · exact mul_eq_zero_of_right _ (singular.2 i)
  · exact mul_eq_zero_of_left (points ⟨⟨hp.1,singular⟩,hp.2⟩) _

/-- The polynomial coefficient range of the exact global determinant
bound, now requiring a covering only of the smooth height-bounded points. -/
def boundedSmoothProjectiveCover : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e δ : ℕ), 1 ≤ e → 2 ≤ δ →
    ∀ E ≥ (1:ℝ), ∃ C : ℝ, ∀ (F : Poly K (e+2)) (T : ℝ), geoForm δ F → 2 ≤ T →
      coeffHeight F ≤ T^E → smoothProjectiveCovering F T (C*projectiveCoverCost e δ T (coeffHeight F))

theorem projectiveCoverAt_of_boundedSmooth (K : Type) [Field K] [NumberField K] (e δ : ℕ) (degree : 1 ≤ δ)
    (bounded : ∀ E ≥ (1:ℝ), ∃ C : ℝ, ∀ (F : Poly K (e+2)) (T : ℝ), geoForm δ F → 2 ≤ T →
      coeffHeight F ≤ T^E → smoothProjectiveCovering F T (C*projectiveCoverCost e δ T (coeffHeight F))) :
    projectiveCoverAt K e δ := by
  apply projectiveCoverAt_of_boundedCoefficients
  intro E hE
  obtain ⟨C,cover⟩ := bounded E hE
  refine ⟨C+(δ-1:ℕ),?_⟩
  intro F T form hT small
  let A := projectiveCoverCost e δ T (coeffHeight F)
  have unit : 1 ≤ A := projectiveCoverCost_one_le e δ hT (Height.one_le_mulHeight _)
  obtain ⟨m,G,size,rest⟩ := projectiveCover_attachSingular F form (by omega)
    (cover F T form hT small)
  refine ⟨m,G,size.trans ?_,rest⟩
  change C*A+(δ-1:ℕ) ≤ (C+(δ-1:ℕ))*A
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg _) unit)

theorem projectiveCover_of_boundedSmooth (bounded : boundedSmoothProjectiveCover) :
    Claim.globalProjectiveCover := fun K _ _ e δ he hδ ↦
  projectiveCoverAt_of_boundedSmooth K e δ (by omega) (bounded K e δ he hδ)

end DimensionGrowth
