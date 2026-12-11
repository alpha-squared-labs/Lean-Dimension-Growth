/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GaussFlatLocus
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Nullstellensatz

/-! A homogeneous equation for the exceptional points in the Fano
incidence of planes of a cubic fourfold. For every contained
three-space choose one nonvertex direction. Its quadratic polar
vanishes whenever the tangent hyperplane contains that three-space.
Their product and a single quintic tangent test give one proper cut. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- Remove the flat tangent directions and the tangent hyperplanes containing
one of the boundedly many maximal linear spaces. The degree of the
exceptional equation depends only on their number. -/
theorem cubic_genericDirections_of_boundedMaximalSpaces {d M : ℕ} {F : Poly k (d+4)}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (rank : 4 ≤ effective F)
    (finite : {U : Submodule k (Vec k (d+4)) | finrank k U = d+2 ∧ ∀ y ∈ U, eval y F = 0}.Finite)
    (card : {U : Submodule k (Vec k (d+4)) | finrank k U = d+2 ∧ ∀ y ∈ U, eval y F = 0}.ncard ≤ M) :
    ∃ (r : ℕ) (G : Poly k (d+4)), 0 < r ∧ r ≤ 5+M*2 ∧ G.IsHomogeneous r ∧ ¬ F ∣ G ∧
      ∀ x : Vec k (d+4), eval x F = 0 → eval x G ≠ 0 →
        ((cubicCodimThreeThrough F x).Finite ∧ (cubicCodimThreeThrough F x).ncard ≤ 6) ∧
          dimAtMost (cubicDirectionCone F x) (d+1:ℕ) := by
  let _ := finite.fintype
  let S := {U : Submodule k (Vec k (d+4)) | finrank k U = d+2 ∧ ∀ y ∈ U, eval y F = 0}
  have direction (U : S) : ∃ v ∈ U.val, polar F v ≠ 0 := by
    apply exists_nonvertex_in_subspace
    rw [show finrank k U.val = d+2 from U.property.1]
    omega
  choose w inside nonzero using direction
  let Q (U : S) := polar F (w U)
  have quad (U : S) : (Q U).IsHomogeneous 2 := cubicPolar_homogeneous hom _
  have proper (U : S) : ¬ F ∣ Q U := by
    intro dvd
    have le := totalDegree_le_of_dvd_of_isDomain dvd (nonzero U)
    rw [hom.totalDegree irr.ne_zero, (quad U).totalDegree (nonzero U)] at le
    omega
  obtain ⟨j, u, testProper⟩ := cubicNonflatCertificate hom irr (by omega)
  let A := tangentPolarTest F j (quadraticGridPoint u)
  have prodHom := IsHomogeneous.prod Finset.univ Q (fun _ ↦ 2) (fun U _ ↦ quad U)
  have deg : (∑ _ : S, 2) ≤ M*2 := by
    simpa [S, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using Nat.mul_le_mul_right 2 card
  refine ⟨5 + ∑ _ : S, 2, A * ∏ U, Q U, by omega, by omega,
    (tangentPolarTest_homogeneous hom j _).mul prodHom, ?_, ?_⟩
  · exact fun dvd ↦ (irr.prime.dvd_or_dvd dvd).elim testProper
      (irr.prime.not_dvd_finsetProd fun U _ ↦ proper U)
  intro x onF good
  have factors : eval x A * ∏ U, eval x (Q U) ≠ 0 := by simpa only [map_mul, map_prod] using good
  have test : eval (tangentDirectionMap (gradientAt F x) j (quadraticGridPoint u)) (polar F x) ≠ 0 := by
    rw [← tangentPolarTest_value]
    exact left_ne_zero_of_mul factors
  have smooth : gradientAt F x ≠ 0 := by
    intro flat
    apply test
    have zero := (cubicPolar_homogeneous hom x).eval_smul (0:k) (0 : Vec k (d+4))
    simpa [flat, tangentDirectionMap_apply, dot] using zero
  apply tangentCubic_directionGeometry hom x onF smooth
    ⟨_, tangentDirection_orthogonal _ _ _, test⟩
  intro U hu
  let i : S := ⟨U, hu⟩
  refine ⟨w i, inside i, ?_⟩
  exact fun z ↦ Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul factors) i (Finset.mem_univ _)
    ((eval_polar_eq_dot_gradient F (w i) x).trans z)

theorem cubic_genericCodimThree_of_boundedMaximalSpaces {d M : ℕ} {F : Poly k (d+4)}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (rank : 4 ≤ effective F)
    (finite : {U : Submodule k (Vec k (d+4)) | finrank k U = d+2 ∧ ∀ y ∈ U, eval y F = 0}.Finite)
    (card : {U : Submodule k (Vec k (d+4)) | finrank k U = d+2 ∧ ∀ y ∈ U, eval y F = 0}.ncard ≤ M) :
    ∃ (r : ℕ) (G : Poly k (d+4)), 0 < r ∧ r ≤ 5+M*2 ∧ G.IsHomogeneous r ∧ ¬ F ∣ G ∧
      ∀ x : Vec k (d+4), eval x F = 0 → eval x G ≠ 0 →
        (cubicCodimThreeThrough F x).Finite ∧ (cubicCodimThreeThrough F x).ncard ≤ 6 := by
  obtain ⟨r,G,pos,deg,hG,proper,h⟩ := cubic_genericDirections_of_boundedMaximalSpaces hom irr rank finite card
  exact ⟨r,G,pos,deg,hG,proper,fun x onF good ↦ (h x onF good).1⟩


/-- A principal open on the cubic on which every fibre of the plane
incidence has at most six geometric points. Its complement has degree
bounded independently of the cubic and all its linear spaces. -/
theorem cubicFourfold_genericPlanes {F : Poly k 6} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (rank : 5 ≤ effective F) (sing : dimAtMost (singularCone F) 3) :
    ∃ (r : ℕ) (G : Poly k 6), 0 < r ∧ r ≤ 6935 ∧ G.IsHomogeneous r ∧ ¬ F ∣ G ∧
      ∀ x : Vec k 6, eval x F = 0 → eval x G ≠ 0 →
        (fourfoldPlanesThrough F x).Finite ∧ (fourfoldPlanesThrough F x).ncard ≤ 6 := by
  obtain ⟨finite,card⟩ := cubicFourfold_containedThreeSpaces hom irr rank sing
  exact cubic_genericCodimThree_of_boundedMaximalSpaces (d := 2) hom irr (by omega) finite card

end DimensionGrowth
