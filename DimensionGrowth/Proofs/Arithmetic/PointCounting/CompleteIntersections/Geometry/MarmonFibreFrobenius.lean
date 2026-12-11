/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveGeometricPoints
public import Mathlib.FieldTheory.Finite.Basic

/-! Galois action on the projective fibre over an algebraic closure. A
coefficient automorphism acts contravariantly on homogeneous ideals. The
action on coordinate lines is the ordinary coordinatewise Galois action. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Projectivization
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n r : ℕ}
local notation "K" => Alg k
local notation "G" => homogeneousSubmodule (Fin n) (K)

def conjugatePolynomials (σ : (K) ≃ₐ[k] (K)) : (G) →+*ᵍ (G) where
  __ := MvPolynomial.map σ.toRingEquiv.toRingHom
  map_mem {d f} hf := (show f.IsHomogeneous d from hf).map _

theorem conjugatePolynomials_surjective (σ : (K) ≃ₐ[k] (K)) :
    Function.Surjective (conjugatePolynomials (n := n) σ) :=
  MvPolynomial.map_surjective _ σ.surjective

def ambientConjugation (σ : (K) ≃ₐ[k] (K)) : Proj (G) ⟶ Proj (G) :=
  Proj.map (conjugatePolynomials σ.symm) (Proj.irrelevant_le_map_of_surjective _ (conjugatePolynomials_surjective _))

/-- Under the closed-point correspondence the induced scheme map acts
on homogeneous-coordinate lines by σ. -/
theorem ambientConjugation_coordinates (σ : (K) ≃ₐ[k] (K)) (p : Point (K) n) :
    ambientConjugation σ (projectiveClosedPointEquiv p).val =
      (projectiveClosedPointEquiv (mapProjectiveCoordinates σ.toRingEquiv.toRingHom p)).val := by
  rw [← p.mk_rep,projectiveClosedPointEquiv_mk]
  let v := coordinateMap σ.toRingEquiv.toRingHom p.rep
  have nonzero : v ≠ 0 := fun h ↦ p.rep_ne_zero
    ((coordinateMap_injective σ.toRingEquiv.toRingHom) (h.trans (map_zero _).symm))
  change _ = (projectiveClosedPointEquiv (mk (K) v nonzero)).val
  rw [projectiveClosedPointEquiv_mk]
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro d f hf
  let τ := σ.symm.toRingEquiv.toRingHom
  change MvPolynomial.map τ f ∈ (vectorPrime p.rep p.rep_ne_zero).asHomogeneousIdeal ↔ _
  have degree : f.IsHomogeneous d := hf
  rw [mem_vectorPrime_iff _ (degree.map _),mem_vectorPrime_iff _ degree]
  have ev := MvPolynomial.map_eval σ.toRingEquiv.toRingHom p.rep (MvPolynomial.map τ f)
  rw [MvPolynomial.map_map] at ev
  have id : σ.toRingEquiv.toRingHom.comp τ = RingHom.id (K) := RingHom.ext σ.apply_symm_apply
  rw [id,MvPolynomial.map_id] at ev
  rw [← map_eq_zero σ.toRingEquiv.toRingHom,ev]
  rfl

section Fibre
variable (fs : Fin r → Poly k n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "fsK" => (fun i ↦ geometric (fs i))
local notation "degrees" => (fun i ↦ (hom i).map (algebraMap k (K)))
local notation "I" => equationsIdeal (K) (fsK) ds (degrees)
local notation "Q" => Katz.quotientPieces (I)
local notation "j" => fibreInclusion (fsK) ds (degrees)
local notation "lines" => fibreClosedEquiv (fsK) ds (degrees)

theorem coefficients_preserve_equations (σ : (K) ≃ₐ[k] (K)) :
    (I).toIdeal ≤ (I).toIdeal.comap (MvPolynomial.map σ.toRingEquiv.toRingHom) := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  change MvPolynomial.map _ (MvPolynomial.map (algebraMap k (K)) (fs i)) ∈ Ideal.span (Set.range (fsK))
  rw [MvPolynomial.map_map,show σ.toRingEquiv.toRingHom.comp (algebraMap k (K)) =
    algebraMap k (K) from RingHom.ext σ.commutes]
  exact Ideal.subset_span (Set.mem_range_self i)

/-- Coefficient conjugation descends to the actual homogeneous quotient. -/
def conjugateFibreRing (σ : (K) ≃ₐ[k] (K)) : (Q) →+*ᵍ (Q) where
  __ := Ideal.quotientMap (I).toIdeal (MvPolynomial.map σ.toRingEquiv.toRingHom)
    (coefficients_preserve_equations fs ds hom σ)
  map_mem {_ _} := by
    rintro ⟨f,hf,rfl⟩
    exact ⟨_,(conjugatePolynomials σ).map_mem hf,rfl⟩

theorem conjugateFibreRing_surjective (σ : (K) ≃ₐ[k] (K)) : Function.Surjective (conjugateFibreRing fs ds hom σ) := by
  intro q
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨g,rfl⟩ := conjugatePolynomials_surjective σ f
  exact ⟨Ideal.Quotient.mk (I).toIdeal g,rfl⟩

def fibreConjugation (σ : (K) ≃ₐ[k] (K)) : Proj (Q) ⟶ Proj (Q) :=
  Proj.map (conjugateFibreRing fs ds hom σ.symm)
    (Proj.irrelevant_le_map_of_surjective _ (conjugateFibreRing_surjective fs ds hom _))

theorem fibreConjugation_coordinates (σ : (K) ≃ₐ[k] (K)) (x : closedPoints (Proj (Q))) :
    (j) (fibreConjugation fs ds hom σ x.val) =
      (projectiveClosedPointEquiv (mapProjectiveCoordinates σ.toRingEquiv.toRingHom ((lines) x).val)).val := by
  rw [← ambientConjugation_coordinates,fibreClosedEquiv_coordinates]
  apply ProjectiveSpectrum.ext
  exact HomogeneousIdeal.ext (Ideal.ext fun _ ↦ Iff.rfl)

theorem fibreConjugation_fixed_iff (σ : (K) ≃ₐ[k] (K)) (x : closedPoints (Proj (Q))) :
    fibreConjugation fs ds hom σ x.val = x.val ↔
      mapProjectiveCoordinates σ.toRingEquiv.toRingHom ((lines) x).val = ((lines) x).val := by
  rw [← (j).isClosedEmbedding.injective.eq_iff,fibreConjugation_coordinates,
    ← fibreClosedEquiv_coordinates (fsK) ds (degrees) x,Subtype.val_inj,Equiv.apply_eq_iff_eq]

variable [Fintype k]
local notation "σq" => FiniteField.frobeniusAlgEquivOfAlgebraic k (K)

/-- Fixed geometric closed points of the coefficient-Frobenius scheme map. -/
def fixedFibrePoints : Set (closedPoints (Proj (Q))) :=
  {x | fibreConjugation fs ds hom (σq) x.val = x.val}

theorem fixedFibrePoints_count : (fixedFibrePoints fs ds hom).ncard = (projectiveLocus fs).ncard := by
  rw [← fixedProjectiveLocus_count (L := K) fs ds hom]
  apply Nat.card_congr
  have fr : (σq).toRingEquiv.toRingHom = (FiniteField.frobeniusAlgHom k (K)).toRingHom :=
    RingHom.ext fun _ ↦ rfl
  let toFixed (x : fixedFibrePoints fs ds hom) : fixedProjectiveLocus (L := K) fs :=
    ⟨((lines) x.val).val,((lines) x.val).property,by
      rw [← fr]
      exact (fibreConjugation_fixed_iff fs ds hom (σq) x.val).mp x.property⟩
  refine Equiv.ofBijective toFixed ?_
  constructor
  · intro a b e
    exact Subtype.ext ((lines).injective (Subtype.ext (congrArg (fun q : fixedProjectiveLocus (L := K) fs ↦ q.val) e)))
  · rintro ⟨p,hp,fixed⟩
    obtain ⟨x,e⟩ := (lines).surjective ⟨p,hp⟩
    refine ⟨⟨x,(fibreConjugation_fixed_iff fs ds hom (σq) x).mpr ?_⟩,Subtype.ext (congrArg (fun q : projectiveLocus (fsK) ↦ q.val) e)⟩
    simpa only [e,fr] using fixed

end Fibre
end DimensionGrowth.Marmon
