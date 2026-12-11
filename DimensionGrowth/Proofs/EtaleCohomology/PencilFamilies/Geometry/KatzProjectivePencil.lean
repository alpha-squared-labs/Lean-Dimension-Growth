/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilFlat
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzHomogeneousQuotient

/-! The proper family in Katz, Lemma 9 and Theorem 13. Projective
coordinates are graded over the parameter ring k[T], so T has degree
zero. Specializing coefficients gives the scheme-theoretic equations
of every member, with their multiplicities. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped Polynomial
namespace DimensionGrowth.Katz
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] {n r : ℕ}
local notation "B" => MvPolynomial (Fin (n+1)) k[X]

/-- The fixed equations of X and the two sections of the same line
bundle in H = T D. In Katz's application D = L G. -/
structure ProjectivePencil (k : Type) [Field k] (n r : ℕ) where
  equations : Fin r → MvPolynomial (Fin (n+1)) k
  homogeneous : ∀ j, ∃ d, (equations j).IsHomogeneous d
  H : MvPolynomial (Fin (n+1)) k
  D : MvPolynomial (Fin (n+1)) k
  degree : ℕ
  homH : H.IsHomogeneous degree
  homD : D.IsHomogeneous degree

namespace ProjectivePencil
variable (F : ProjectivePencil k n r)

def memberEquation : B :=
  map Polynomial.C F.H - C Polynomial.X * map Polynomial.C F.D

def ideal : HomogeneousIdeal (homogeneousSubmodule (Fin (n+1)) k[X]) := by
  let generators := insert F.memberEquation (Set.range fun j ↦ map Polynomial.C (F.equations j))
  refine ⟨Ideal.span generators, Ideal.homogeneous_span _ _ ?_⟩
  rintro _ (rfl | ⟨j,rfl⟩)
  · exact ⟨_,(F.homH.map _).sub ((F.homD.map _).C_mul _)⟩
  · obtain ⟨d,hd⟩ := F.homogeneous j
    exact ⟨d,hd.map _⟩

/-- Extension of the homogeneous ideal along T ↦ t retains exactly
the fixed equations and H − t D, over any field extension. -/
theorem ideal_at {E : Type} [Field E] [Algebra k E] (t : E) :
    F.ideal.toIdeal.map (map (Polynomial.eval₂RingHom (algebraMap k E) t)) =
      Ideal.span (insert (map (algebraMap k E) F.H - C t * map (algebraMap k E) F.D)
        (Set.range fun j ↦ map (algebraMap k E) (F.equations j))) := by
  let ev := Polynomial.eval₂RingHom (algebraMap k E) t
  have comp : ev.comp Polynomial.C = algebraMap k E := RingHom.ext fun a ↦ Polynomial.eval₂_C ..
  change (Ideal.span _).map (map ev) = _
  rw [Ideal.map_span,Set.image_insert_eq,← Set.range_comp]
  simp only [memberEquation,map_sub,map_mul,map_C,map_map,comp,Function.comp_def]
  rw [show ev Polynomial.X = t from Polynomial.eval₂_X ..]

abbrev grading := quotientPieces F.ideal
abbrev totalSpace := Proj F.grading

def projection : F.totalSpace ⟶ Spec (.of k[X]) :=
  Proj.toSpecZero F.grading ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] (F.grading 0)))

instance projection_proper : IsProper F.projection := by
  let I := F.ideal
  let A := B ⧸ I.toIdeal
  have : IsScalarTower k[X] (F.grading 0) A :=
    ⟨fun r a x ↦ smul_mul_assoc r (a : A) x⟩
  have : Algebra.FiniteType (F.grading 0) A :=
    .of_restrictScalars_finiteType k[X] _ _
  have onto : Function.Surjective (algebraMap k[X] (F.grading 0)) := by
    intro x
    obtain ⟨p,hp,hx⟩ := Submodule.mem_map.mp x.property
    rw [mem_homogeneousSubmodule,← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at hp
    refine ⟨p.coeff 0,Subtype.ext ?_⟩
    exact (congrArg (Ideal.Quotient.mk I.toIdeal) hp.symm).trans hx
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k[X] (F.grading 0)))) :=
    IsClosedImmersion.spec_of_surjective _ onto
  exact inferInstanceAs (IsProper (Proj.toSpecZero F.grading ≫ _))

end ProjectivePencil
end DimensionGrowth.Katz
