/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjectiveCover

/-! The actual normalized incidence over any coefficient ring has a
principal affine projective complement. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {R : Type} [CommRing R] {n : ℕ} (u : Fin n → R)
local notation "G" => homogeneousSubmodule (Fin (n+1)) R

/-- Homogeneous equation of the normalized section in the original coordinates. -/
def projectiveIncidenceEquation : MvPolynomial (Fin (n+1)) R :=
  X 0 - rename Fin.succ (linearIntercept u)

theorem projectiveIncidenceEquation_homogeneous : (projectiveIncidenceEquation u).IsHomogeneous 1 :=
  (isHomogeneous_X R 0).sub ((linearIntercept_homogeneous u).rename_isHomogeneous)

/-- The open complement of the actual closed immersion is the principal
projective open defined by its linear equation. -/
theorem incidenceComplement_eq_basicOpen :
    incidenceComplement (projectiveIncidence u) = Proj.basicOpen (G) (projectiveIncidenceEquation u) := by
  let q := projectiveIncidenceGraded u
  let eqn := projectiveIncidenceEquation u
  have surj := projectiveIncidenceGraded_surjective u
  have ker : RingHom.ker q.toRingHom = Ideal.span {eqn} := projectiveIncidenceGraded_kernel u
  have killed : q eqn = 0 := by
    change eqn ∈ RingHom.ker q.toRingHom
    rw [ker]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply TopologicalSpace.Opens.ext
  ext x
  change (x ∉ Set.range (projectiveIncidence u).base) ↔ eqn ∉ x.asHomogeneousIdeal
  apply not_congr
  constructor
  · rintro ⟨y,rfl⟩
    change q eqn ∈ y.asHomogeneousIdeal
    rw [killed]
    exact y.asHomogeneousIdeal.toIdeal.zero_mem
  · intro mem
    let J := x.asHomogeneousIdeal.map q
    have contain : RingHom.ker q.toRingHom ≤ x.asHomogeneousIdeal.toIdeal :=
      ker ▸ (Ideal.span_singleton_le_iff_mem _).2 mem
    have recover : (J.comap q).toIdeal = x.asHomogeneousIdeal.toIdeal :=
      (Ideal.comap_map_of_surjective _ surj _).trans (by
        rw [← RingHom.ker_eq_comap_bot]; exact sup_eq_left.2 contain)
    have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
    let y : ProjectiveSpectrum (homogeneousSubmodule (Fin n) R) :=
      { asHomogeneousIdeal := J
        isPrime := Ideal.map_isPrime_of_surjective surj contain
        not_irrelevant_le := fun le ↦ x.not_irrelevant_le (by
          change (HomogeneousIdeal.irrelevant (G)).toIdeal ≤ x.asHomogeneousIdeal.toIdeal
          rw [← recover]
          apply (HomogeneousIdeal.toIdeal_irrelevant_le _).2
          intro i pos z hz
          exact le (HomogeneousIdeal.mem_irrelevant_of_mem _ pos (GradedRingHom.map_mem q hz))) }
    exact ⟨y, ProjectiveSpectrum.ext (HomogeneousIdeal.ext recover)⟩

/-- The hyperplane complement is affine over every coefficient ring,
including after substitution of geometric generic coefficients. -/
theorem projectiveIncidenceComplement_isAffine :
    IsAffine (incidenceComplement (projectiveIncidence u)).toScheme := by
  rw [incidenceComplement_eq_basicOpen u]
  exact Proj.isAffineOpen_basicOpen (G) _ (projectiveIncidenceEquation_homogeneous u) (by decide : 0 < 1)

end DimensionGrowth.BettiIncidenceBaseChange
