/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineConstructibleCoordinates

/-! One affine presentation of an ordered power of a parameter scheme.
Each block carries its own copy of the original relations. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.AffineTuplePresentation

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {n : ℕ}

def block (r : ℕ) (i : Fin r) : Poly k n →ₐ[k] Poly k (r*n) :=
  rename fun j ↦ finProdFinEquiv (i,j)

/-- Relations of the given presentation, imposed in each marked block. -/
def relations (π : Poly k n →ₐ[k] A) (r : ℕ) : Ideal (Poly k (r*n)) :=
  Ideal.span {g | ∃ (i : Fin r) (f : Poly k n), π f = 0 ∧ block r i f = g}

abbrev CoordRing (π : Poly k n →ₐ[k] A) (r : ℕ) := Poly k (r*n) ⧸ relations π r

def presentation (π : Poly k n →ₐ[k] A) (r : ℕ) : Poly k (r*n) →ₐ[k] CoordRing π r :=
  Ideal.Quotient.mkₐ k (relations π r)

theorem presentation_surjective (π : Poly k n →ₐ[k] A) (r : ℕ) :
    Function.Surjective (presentation π r) := Ideal.Quotient.mk_surjective

/-- The morphism to the `i`-th copy of the parameter scheme, on coordinate rings. -/
def mark (π : Poly k n →ₐ[k] A) (onto : Function.Surjective π) (r : ℕ) (i : Fin r) :
    A →ₐ[k] CoordRing π r :=
  π.liftOfSurjective onto ((presentation π r).comp (block r i)) fun f hf ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, f, hf, rfl⟩)

@[simp] theorem mark_presentation (π : Poly k n →ₐ[k] A) (onto : Function.Surjective π)
    (r : ℕ) (i : Fin r) (f : Poly k n) :
    mark π onto r i (π f) = presentation π r (block r i f) :=
  π.liftOfSurjective_apply onto ((presentation π r).comp (block r i)) _ f

theorem coordinates_mark (π : Poly k n →ₐ[k] A) (onto : Function.Surjective π)
    (r : ℕ) (e : CoordRing π r →ₐ[k] k) (i : Fin r) (j : Fin n) :
    affinePresentationCoordinates (presentation π r) e (finProdFinEquiv (i,j)) =
      affinePresentationCoordinates π (e.comp (mark π onto r i)) j := by
  simp [affinePresentationCoordinates, mark, block]

/-- Every ordered tuple of rational points is realized by one point of the
presentation. This applies also when the tuple or the coordinate block is empty. -/
theorem marks_surjective (π : Poly k n →ₐ[k] A) (onto : Function.Surjective π) (r : ℕ) :
    Function.Surjective (fun e : CoordRing π r →ₐ[k] k ↦ fun i ↦ e.comp (mark π onto r i)) := by
  intro p
  let coords (v : Fin (r*n)) : k :=
    let ij := finProdFinEquiv.symm v
    p ij.1 (π (X ij.2))
  have restrict (i : Fin r) : (aeval coords).comp (block r i) = (p i).comp π := by
    ext j
    simp only [AlgHom.comp_apply, block, rename_X, aeval_X, coords, Equiv.symm_apply_apply]
  have vanish : relations π r ≤ RingHom.ker (aeval (R := k) coords).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, f, hf, rfl⟩
    change ((aeval coords).comp (block r i)) f = 0
    rw [restrict, AlgHom.comp_apply, hf, map_zero]
  let e := Ideal.Quotient.liftₐ (relations π r) (aeval coords) (fun _ h ↦ vanish h)
  refine ⟨e, funext fun i ↦ ?_⟩
  ext a
  obtain ⟨f, rfl⟩ := onto a
  change e (mark π onto r i (π f)) = p i (π f)
  rw [mark_presentation]
  exact DFunLike.congr_fun (restrict i) f

end DimensionGrowth.AffineTuplePresentation
