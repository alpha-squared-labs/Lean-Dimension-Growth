/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzHomogeneousQuotient
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.Basic

/-! The projective family over the integer polynomial ring of coefficients.
The multi-degree is fixed. Every homogeneous system of this multi-degree
over a finite field specializes from the same proper family. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev ParameterRing (n r b : ℕ) := MvPolynomial (Fin r × AffineTerms n b) ℤ

variable {n r b : ℕ}

/-- Integral equations of each multi-degree on the common coefficient space. -/
def universalForms (ds : Fin r → Fin (b+1)) (i : Fin r) : Poly (ParameterRing n r b) n :=
  homogeneousComponent (ds i) (affineFromCoefficients (fun t : AffineTerms n b ↦ X (i,t)))

def specializeCoefficients {R : Type} [CommRing R] (fs : Fin r → Poly R n) : ParameterRing n r b →+* R :=
  eval₂Hom (Int.castRingHom R) (fun a ↦ (fs a.1).coeff a.2.val)

/-- Coefficient specialization recovers each given homogeneous equation. -/
theorem specialize_universalForms {R : Type} [CommRing R] (fs : Fin r → Poly R n)
    (ds : Fin r → Fin (b+1)) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) (i : Fin r) :
    map (specializeCoefficients fs) (universalForms (n := n) ds i) = fs i := by
  rw [universalForms,boundary_map_homogeneousComponent,map_affineFromCoefficients]
  have eval : specializeCoefficients fs ∘ (fun t : AffineTerms n b ↦ (X (i,t) : ParameterRing n r b)) =
      fun t ↦ (fs i).coeff t.val := by funext t; simp [specializeCoefficients]
  rw [eval,affineFromCoefficients_recover _ ((hom i).totalDegree_le.trans (Nat.le_of_lt_succ (ds i).isLt)),
    homogeneousComponent_eq_self (hom i)]

def parameterPoint {k : Type} [Field k] (fs : Fin r → Poly k n) :
    GeometricPoint (Spec (.of (ParameterRing n r b))) where
  residueField := Alg k
  hom := Spec.map (CommRingCat.ofHom ((algebraMap k (Alg k)).comp (specializeCoefficients fs)))

section Family
variable (R : Type) [CommRing R] (fs : Fin r → Poly R n)
    (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "𝒜" => homogeneousSubmodule (Fin n) R

/-- Scheme-theoretic ideal of the complete intersection. -/
def equationsIdeal : HomogeneousIdeal (𝒜) :=
  ⟨Ideal.span (Set.range fs), Ideal.homogeneous_span _ _ (by
    rintro _ ⟨i,rfl⟩
    exact ⟨ds i,hom i⟩)⟩

local notation "I" => equationsIdeal R fs ds hom
local notation "Q" => Katz.quotientPieces (I)

def projectiveProjection : Proj (Q) ⟶ Spec (.of R) :=
  Proj.toSpecZero (Q) ≫ Spec.map (CommRingCat.ofHom (algebraMap R ((Q) 0)))

/-- Properness of the family holds over its entire coefficient base. -/
instance projectiveProjection_proper : IsProper (projectiveProjection R fs ds hom) := by
  let S := Poly R n ⧸ (I).toIdeal
  let : IsScalarTower R ((Q) 0) S := by
    constructor
    intro a z y
    change (a • z.val)*y = a • (z.val*y)
    exact smul_mul_assoc a z.val y
  let : Algebra.FiniteType ((Q) 0) S := Algebra.FiniteType.of_restrictScalars_finiteType R _ S
  have onto : Function.Surjective (algebraMap R ((Q) 0)) := by
    intro a
    obtain ⟨f,hf,eq⟩ := a.property
    obtain ⟨c,e⟩ : ∃ c : R, C c = f := ⟨_,((totalDegree_eq_zero_iff_eq_C).mp
      ((totalDegree_zero_iff_isHomogeneous (p := f)).mpr hf)).symm⟩
    exact ⟨c,Subtype.ext ((congrArg (Ideal.Quotient.mkₐ R (I).toIdeal) e).trans eq)⟩
  let : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R ((Q) 0)))) :=
    IsClosedImmersion.spec_of_surjective _ onto
  unfold projectiveProjection
  infer_instance

end Family

/-- The homogeneous ideal specializes scheme-theoretically, including in
residue characteristics dividing one of the degrees. -/
theorem specialize_equationsIdeal {R : Type} [CommRing R] (fs : Fin r → Poly R n)
    (ds : Fin r → Fin (b+1)) (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    Ideal.map (map (specializeCoefficients fs))
        (equationsIdeal (ParameterRing n r b) (universalForms ds) (fun i ↦ (ds i).val)
          (fun _ ↦ homogeneousComponent_mem ..)).toIdeal =
      (equationsIdeal R fs (fun i ↦ (ds i).val) hom).toIdeal := by
  change Ideal.map _ (Ideal.span _) = Ideal.span _
  rw [Ideal.map_span,← Set.range_comp' (map (specializeCoefficients (b := b) fs)) (universalForms ds)]
  congr 2
  funext i
  exact specialize_universalForms fs ds hom i

end DimensionGrowth.Marmon
