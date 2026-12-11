/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricRestriction
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonRestrictionComposition
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveSpaceFirst
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticFibre
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.CohomologyVanishingTransport

/-! The first odd degree of the actual geometric complete-intersection fibre. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Module
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
  complementBinaryHasSheafify complementBinaryHasExt
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "line" X:arg => constantModuleSheaf (ZMod 2) (Scheme.smallEtaleTopology X)

/-- Actual constant Yoneda restriction along an isomorphism of schemes. -/
theorem finiteConstantRestriction_of_isIso {X Y : Scheme.{0}} (g : Y ⟶ X) [IsIso g] (m i : ℕ) :
    Function.Bijective (constantExtRestriction (ZMod m) g i) := by
  obtain ⟨s,t,square⟩ := finiteConstantRestrictionSquare g m i
  have bij := bijective_etaleCohomologyRestrictionMap_of_isIso g
    (projectiveConstantCoefficient X m) i
  constructor
  · intro x y eq
    exact s.injective (bij.1 ((square x).symm.trans ((congrArg t eq).trans (square y))))
  · intro y
    obtain ⟨x, eq⟩ := bij.2 (t y)
    refine ⟨s.symm x,t.injective ?_⟩
    rw [square, s.apply_symm_apply]
    exact eq

/-- In dimension at least two weak Lefschetz kills the first group on
the original homogeneous closed scheme. -/
theorem projectiveFibre_firstConstantExt {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (inputs : OpenBinaryDualityInputs K) {N r : ℕ} (fs : Fin (r+1) → Poly K (N+1))
    (ds : Fin (r+1) → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i+1))
    (dimension : affineDim (locus fs) = ↑(N-r)) (high : 1 < N-(r+1)) :
    let Y := (Arrow.mk (fibreInclusion fs (fun i ↦ ds i+1) hom)).left
    Subsingleton (Ext (line Y) (line Y) 1) := by
  have vanish := projectiveSpace_firstConstantExt (K := K) N (by omega)
  have res := (projectiveFibre_constantExtRestriction inputs fs ds hom (by omega) dimension 0 1 high.le).2 high
  simpa using res.2.subsingleton

/-- The same vanishing on the field base change of the original arithmetic
projection, where the coefficient tower and geometric Frobenius are defined. -/
theorem projectiveGeometricFibre_firstConstantExt {k : Type} [Field k] [NeZero (2 : Alg k)]
    (inputs : OpenBinaryDualityInputs (Alg k)) {N r : ℕ} (fs : Fin (r+1) → Poly k (N+1))
    (ds : Fin (r+1) → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i+1))
    (dimension : affineDim (locus (fun i ↦ geometric (fs i))) = ↑(N-r)) (high : 1 < N-(r+1)) :
    let Y := fieldBaseChange (Over.mk (projectiveProjection k fs (fun i ↦ ds i+1) hom)) (Alg k)
    Subsingleton (Ext (line Y) (line Y) 1) := by
  let cart := projectiveProjection_baseChange (S := Alg k) fs (fun i ↦ ds i+1) hom
  have closed := projectiveFibre_firstConstantExt inputs (fun i ↦ geometric (fs i)) ds
    (fun i ↦ (hom i).map _) dimension high
  refine ⟨fun x y ↦ (finiteConstantRestriction_of_isIso cart.choose_spec.isoPullback.hom 2 1).1 ?_⟩
  exact closed.elim _ _

/-- For a projective surface, degree one is the only positive degree below
the middle. Thus the finite low-degree Tate input of the counting theorem
follows from the two geometric duality inputs, uniformly in the degrees. -/
theorem projectiveFiniteTate_surface {k : Type} [Field k] [Fintype k] [NeZero (2 : Alg k)]
    (inputs : OpenBinaryDualityInputs (Alg k)) {N r b : ℕ}
    (ds : Fin (r+1) → Fin (b+1)) (fs : Fin (r+1) → Poly k (N+1))
    (hom : ∀ i, (fs i).IsHomogeneous (ds i)) (positive : ∀ i, 0 < (ds i).val)
    (dimension : affineDim (locus (fun i ↦ geometric (fs i))) = ↑(N-r)) (surface : N-(r+1) = 2)
    (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q) :
    projectiveFiniteTate ds fs hom p q card := by
  intro i hi low
  have : i = 1 := by omega
  subst i
  let e (j : Fin (r+1)) := (ds j).val - 1
  have deq (j) : e j + 1 = (ds j).val := Nat.sub_add_cancel (positive j)
  let vanishes (D : Fin (r+1) → ℕ) := ∀ H : ∀ j, (fs j).IsHomogeneous (D j),
    let Y := fieldBaseChange (Over.mk (projectiveProjection k fs D H)) (Alg k)
    Subsingleton (Ext (line Y) (line Y) 1)
  have h : vanishes (fun j ↦ e j + 1) :=
    fun H ↦ projectiveGeometricFibre_firstConstantExt inputs fs e H dimension (by omega)
  exact ((funext deq) ▸ h : vanishes (fun j ↦ (ds j).val)) hom

end DimensionGrowth.Marmon
