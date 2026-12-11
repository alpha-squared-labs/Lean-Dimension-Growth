/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonPlaneCurve
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveSmoothness
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleBaseChange
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-! Irreducibility of the quotient Proj over the original field and after
base change, with the Jacobian criterion for a nonlinear hypersurface. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type} [Field k] {n r : ℕ}

/-- The zero homogeneous prime is generic on the actual quotient Proj.
A surviving original coordinate makes this prime relevant. -/
theorem projectiveFibre_irreducible (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i)) (prime : IsProjectiveIdeal (Ideal.span (Set.range fs))) :
    IrreducibleSpace (AlgebraicGeometry.Proj (Katz.quotientPieces (equationsIdeal k fs ds hom))) := by
  let I := equationsIdeal k fs ds hom
  let J := Katz.quotientPieces I
  have : I.toIdeal.IsPrime := prime.2.1
  obtain ⟨j, unvanished⟩ := prime.2.2
  have survives : Ideal.Quotient.mk I.toIdeal (X j) ≠ 0 := fun h ↦ unvanished (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have linear : Ideal.Quotient.mk I.toIdeal (X j) ∈ J 1 := ⟨X j, isHomogeneous_X k j, rfl⟩
  let η : ProjectiveSpectrum J := {
    asHomogeneousIdeal := ⊥
    isPrime := by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot
    not_irrelevant_le := by
      intro inc
      have mem := inc (HomogeneousIdeal.mem_irrelevant_of_mem J Nat.one_pos linear)
      exact survives ((Ideal.mem_bot).mp (show Ideal.Quotient.mk I.toIdeal (X j) ∈ (⊥ : Ideal _) from mem)) }
  have generic : IsGenericPoint η Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (ProjectiveSpectrum.le_iff_mem_closure J η x).mp (show η.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  exact (irreducibleSpace_def _).mpr generic.isIrreducible

/-- Primality and relevance after passing to the algebraic closure yield
geometric irreducibility of the original projective morphism. -/
theorem projectiveProjection_geometricallyIrreducible (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i))
    (prime : IsProjectiveIdeal (Ideal.span (Set.range (fun i ↦ geometric (fs i))))) :
    GeometricallyIrreducible (projectiveProjection k fs ds hom) := by
  let f := projectiveProjection k fs ds hom
  let h := Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))
  obtain ⟨g, square⟩ := projectiveProjection_baseChange (S := Alg k) fs ds hom
  have : IrreducibleSpace ↥(AlgebraicGeometry.Proj (Katz.quotientPieces
      (equationsIdeal (Alg k) (fun i ↦ MvPolynomial.map (algebraMap k (Alg k)) (fs i)) ds
        (fun i ↦ (hom i).map _)))) := projectiveFibre_irreducible _ _ _ prime
  have : IrreducibleSpace ↥(CategoryTheory.Limits.pullback (C := Scheme.{0}) f h) :=
    square.isoPullback.hom.surjective.irreducibleSpace square.isoPullback.hom.continuous
  exact (geometricallyIrreducible_iff_baseChange_fieldExtension k (Alg k) f).2
    (geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed (Alg k) _ _)

/-- A smooth nonlinear projective hypersurface in dimension at least two
has an irreducible fibre after every field extension. -/
theorem smoothHypersurface_geometricallyIrreducible {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (F : Poly k (n+1)) (hom : F.IsHomogeneous d)
    (smooth : dimAtMost (singularCI (fun _ : Fin 1 ↦ geometric F)) 0) :
    GeometricallyIrreducible (projectiveProjection k (fun _ : Fin 1 ↦ F) (fun _ ↦ d) (fun _ ↦ hom)) := by
  apply projectiveProjection_geometricallyIrreducible
  rw [Set.range_const]
  exact projectiveIdeal_of_irreducibleForm (hom.map _) (smoothHypersurface_geometricIrreducible hn F hom (by omega) smooth) hd

/-- The smoothness given by the homogeneous Jacobian criterion also
supplies geometric reducedness, hence a geometrically integral scheme. -/
theorem smoothHypersurface_geometricallyIntegral {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d)
    (F : Poly k (n+1)) (hom : F.IsHomogeneous d)
    (smooth : dimAtMost (singularCI (fun _ : Fin 1 ↦ geometric F)) 0) :
    GeometricallyIntegral (projectiveProjection k (fun _ : Fin 1 ↦ F) (fun _ ↦ d) (fun _ ↦ hom)) := by
  let f := projectiveProjection k (fun _ : Fin 1 ↦ F) (fun _ ↦ d) (fun _ ↦ hom)
  have : Smooth f := projectiveProjection_smooth_of_geometric _ _ (fun _ ↦ by omega) _ smooth
  have : GeometricallyReduced f := geometricallyReduced_of_smooth _
  have : GeometricallyIrreducible f := smoothHypersurface_geometricallyIrreducible hn hd F hom smooth
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f

end DimensionGrowth.Marmon
