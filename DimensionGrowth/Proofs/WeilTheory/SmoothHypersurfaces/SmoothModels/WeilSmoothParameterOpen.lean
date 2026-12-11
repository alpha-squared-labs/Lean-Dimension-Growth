/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveGeometricPoints
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The discriminant open in Deligne, Weil I (8.10), via the proper
projection of the common projective zero set of a form and its derivatives. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveCohomology
namespace DimensionGrowth.WeilDeformation
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}

/-- The relative projective singular locus of the leading form. -/
def projectiveSingularSet (H : Poly R (m+1)) : Set (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (m+1)) R)) :=
  ProjectiveSpectrum.zeroLocus _ (insert H (Set.range (fun i ↦ pderiv i H)))

theorem mem_projectiveSingularSet (H : Poly R (m+1)) (x : ProjectiveSpectrum (homogeneousSubmodule (Fin (m+1)) R)) :
    x ∈ projectiveSingularSet H ↔ H ∈ x.asHomogeneousIdeal ∧ ∀ i, pderiv i H ∈ x.asHomogeneousIdeal := by
  change (insert H (Set.range (fun i ↦ pderiv i H)) ⊆ (x.asHomogeneousIdeal : Set (Poly R (m+1)))) ↔ _
  rw [Set.insert_subset_iff,Set.range_subset_iff]
  rfl

/-- Properness makes the parameters with empty projective singular locus an open subscheme. -/
def smoothFormOpen (H : Poly R (m+1)) : (Spec (.of R)).Opens :=
  ⟨(projModelToSpec R m '' projectiveSingularSet H)ᶜ,
    ((projModelToSpec R m).isClosedMap _ (ProjectiveSpectrum.isClosed_zeroLocus _ _)).isOpen_compl⟩

theorem projectiveSingularSet_baseChange (f : R →+* S) (H : Poly R (m+1)) :
    projModelMap m f ⁻¹' projectiveSingularSet H = projectiveSingularSet (map f H) := by
  ext x
  refine (mem_projectiveSingularSet H (projModelMap m f x)).trans (Iff.trans ?_ (mem_projectiveSingularSet (map f H) x).symm)
  change (map f H ∈ x.asHomogeneousIdeal ∧ ∀ i, map f (pderiv i H) ∈ x.asHomogeneousIdeal) ↔ _
  simp only [pderiv_map]

/-- This open commutes with arbitrary changes of the coefficient ring. -/
theorem smoothFormOpen_baseChange (f : R →+* S) (H : Poly R (m+1)) :
    Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ smoothFormOpen H = smoothFormOpen (map f H) := by
  apply TopologicalSpace.Opens.ext
  change _ ⁻¹' (_ '' _)ᶜ = (_ '' _)ᶜ
  rw [Set.preimage_compl,← Scheme.image_preimage_eq_of_isPullback (isPullback_projModelToSpec R S m f).flip,
    projectiveSingularSet_baseChange]

variable {K : Type} [Field K] [IsAlgClosed K]

/-- Over an algebraically closed field the scheme criterion is exactly the
geometric singular-cone test used in WEIL1. -/
theorem smoothFormOpen_geometric (H : Poly K (m+1)) (d : ℕ) (hom : H.IsHomogeneous (d+1)) :
    IsLocalRing.closedPoint K ∈ smoothFormOpen H ↔ singularCone H ⊆ {0} := by
  constructor
  · intro good x sing
    by_contra nonzero
    have nx : x ≠ 0 := nonzero
    let y := Marmon.vectorPrime x nx
    apply good
    refine ⟨y,(mem_projectiveSingularSet H y).2 ⟨(Marmon.mem_vectorPrime_iff nx hom).2 sing.1,
      fun i ↦ (Marmon.mem_vectorPrime_iff nx (show (pderiv i H).IsHomogeneous d from hom.pderiv)).2 (sing.2 i)⟩,
      Subsingleton.elim _ _⟩
  · rintro good ⟨y,mem,_⟩
    obtain ⟨hy,grad⟩ := (mem_projectiveSingularSet H y).1 mem
    apply y.not_irrelevant_le
    apply (Stacks.AlgebraicGeometry.SegreChartProduct.irrelevant_le_span_X K (Fin (m+1))).trans
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change X i ∈ y.asHomogeneousIdeal.toIdeal
    have : y.asHomogeneousIdeal.toIdeal.IsPrime := y.isPrime
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) y.asHomogeneousIdeal.toIdeal]
    intro x zero
    have sing : x ∈ singularCone H := ⟨zero H hy,fun j ↦ zero _ (grad j)⟩
    have hx : x = 0 := good sing
    simp [hx]

/-- Test at any geometric field-valued parameter, including nonclosed images. -/
theorem mem_smoothFormOpen_iff (f : R →+* K) (H : Poly R (m+1)) (d : ℕ) (hom : H.IsHomogeneous (d+1)) :
    Spec.map (CommRingCat.ofHom f) (IsLocalRing.closedPoint K) ∈ smoothFormOpen H ↔
      singularCone (map f H) ⊆ {0} := by
  change _ ∈ (Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ smoothFormOpen H) ↔ _
  rw [smoothFormOpen_baseChange]
  exact smoothFormOpen_geometric _ d (hom.map f)

end DimensionGrowth.WeilDeformation
