/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreReductionTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.AffineCubicClosure
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import Mathlib.Algebra.MvPolynomial.Funext

/-! Integral models of the smooth boundary cubic and the projective
closure in the original last-coordinate affine chart of the strong coefficient-height cutoff. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The full singularity test includes the equation as well as all
partials. It is therefore valid after a change of characteristic. -/
theorem singularCone_reductionTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a ∈ H, φ a = 0 ↔ ψ a = 0) →
      singularCone (map φ F) ⊆ {0} → singularCone (map ψ F) ⊆ {0} := by
  let G : Fin (n+1) → Poly R n := Fin.cons F (fun j ↦ pderiv j F)
  choose H test using fun i : Fin n ↦ chartSolubility_tests (X i) G
  have eqs (k : Type) [Field k] (φ : R →+* k) (x : Vec k n) :
      (∀ j, eval₂ φ x (G j) = 0) ↔ x ∈ singularCone (map φ F) := by
    rw [Fin.forall_fin_succ]
    simp only [G,Fin.cons_zero,Fin.cons_succ,singularCone,Set.mem_ofPred_eq,pderiv_map,eval_map]
  refine ⟨Finset.univ.biUnion H,?_⟩
  intro k l _ _ _ _ φ ψ same smooth x hx
  change x = 0
  funext i
  by_contra nz
  obtain ⟨y,hy,yi⟩ := (test i k l φ ψ (fun a ha ↦ same a (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ i,ha⟩))).mpr ⟨x,(eqs l ψ x).mpr hx,by simpa using nz⟩
  have zero : y = 0 := smooth ((eqs k φ y).mp hy)
  exact yi (by simp [zero])

/-- Homogenize over the parameter ring before passing to either field. -/
@[expose] def integralCubicClosure {R : Type} [CommRing R] (P : Poly R 3) : Poly R 4 :=
  ∑ t ∈ Finset.range 4, X (Fin.last 3)^(3-t) * rename Fin.castSucc (homogeneousComponent t P)

theorem integralCubicClosure_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : Poly R 3) :
    map φ (integralCubicClosure P) = integralCubicClosure (map φ P) := by
  simp only [integralCubicClosure,map_sum,map_mul,map_pow,map_X,map_rename,boundary_map_homogeneousComponent]

/-- Identify the specialized model with the actual affine cubic closure
used by the line and polar counts. -/
theorem integralCubicClosure_field {k : Type} [Field k] (f : Poly k 3) :
    integralCubicClosure f = affineCubicClosure f 1 0 := by
  have proj : linearPullback (scaledChartMap (1:k) (0 : Vec k 3)) = rename Fin.castSucc := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [linearPullback,linForm,LinearMap.toMatrix'_apply,scaledChartMap,Pi.single_apply,
      apply_ite,ite_mul,Finset.sum_ite_eq]
    rfl
  simp only [affineCubicClosure,integralCubicClosure,proj]
  rfl

end DimensionGrowth
