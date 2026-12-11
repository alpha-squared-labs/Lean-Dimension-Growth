/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonComplementDuality
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantRestrictionComparison
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveOpenTrace
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type} [Field K] {N r : ℕ} (fs : Fin (r+1) → Poly K (N+1))

private theorem projectiveComplement_nonempty (properLocus : locus fs ≠ Set.univ) :
    Nonempty (projectiveComplement fs).toScheme := by
  have existsNe : ∃ i, fs i ≠ 0 := by
    by_contra! h
    apply properLocus
    exact Set.eq_univ_of_forall fun x i ↦ by simp [h i]
  obtain ⟨i, hi⟩ := existsNe
  let p := genericPoint K N
  refine ⟨⟨p, TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩⟩⟩
  rw [Proj.mem_basicOpen]
  exact fun h ↦ hi (eq_zero_of_mem_bot K N h)


open Stacks.EtaleCohomology
/-- For a homogeneous cone of the expected positive codimension, the two
field-wide binary duality inputs yield weak Lefschetz for all finite levels. -/
theorem projectiveFibre_restriction_of_geometricDuality {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (inputs : OpenBinaryDualityInputs K)
    {N r : ℕ} (fs : Fin (r+1) → Poly K (N+1)) (ds : Fin (r+1) → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1)) (room : r < N)
    (dimension : affineDim (locus fs) = ↑(N-r)) (a q : ℕ) (low : q ≤ N-(r+1)) :
    let f := etaleCohomologyRestrictionMap.{0,0,1} (fibreInclusion fs (fun i ↦ ds i+1) hom)
      (projectiveConstantCoefficient _ (2^(a+1))) q
    Function.Injective f ∧ (q < N-(r+1) → Function.Bijective f) := by
  have properLocus : locus fs ≠ Set.univ := by
    intro eq
    rw [eq, affineDim_univ] at dimension
    have : N + 1 = N - r := by exact_mod_cast dimension
    omega
  exact projectiveFibre_restriction_of_extDuality fs ds hom room
    (projectiveOpenTrace inputs _ (projectiveComplement_nonempty fs properLocus)) a q low

/-- Weak Lefschetz on the finite Yoneda groups used by the arithmetic
Frobenius tower, with the closed immersion induced by the given equations. -/
theorem projectiveFibre_constantExtRestriction {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (inputs : OpenBinaryDualityInputs K)
    {N r : ℕ} (fs : Fin (r+1) → Poly K (N+1)) (ds : Fin (r+1) → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1)) (room : r < N)
    (dimension : affineDim (locus fs) = ↑(N-r)) (a q : ℕ) (low : q ≤ N-(r+1)) :
    let f := constantExtRestriction (ZMod (2^(a+1))) (fibreInclusion fs (fun i ↦ ds i+1) hom) q
    Function.Injective f ∧ (q < N-(r+1) → Function.Bijective f) := by
  obtain ⟨s,t,square⟩ := finiteConstantRestrictionSquare (fibreInclusion fs (fun i ↦ ds i+1) hom) (2^(a+1)) q
  obtain ⟨inj,bij⟩ := projectiveFibre_restriction_of_geometricDuality inputs fs ds hom room dimension a q low
  have mono : Function.Injective (constantExtRestriction (ZMod (2^(a+1))) (fibreInclusion fs _ hom) q) := by
    intro x y eq
    exact s.injective (inj ((square x).symm.trans ((congrArg t eq).trans (square y))))
  refine ⟨mono,fun h ↦ ⟨mono, ?_⟩⟩
  intro y
  obtain ⟨x, eq⟩ := (bij h).2 (t y)
  refine ⟨s.symm x, t.injective ?_⟩
  rw [square, s.apply_symm_apply]
  exact eq

end DimensionGrowth.Marmon
