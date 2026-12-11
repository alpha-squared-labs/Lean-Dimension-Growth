/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonAmbientArithmetic
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticPointGenerator
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MvPolynomial
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.ProjectiveCohomology
namespace DimensionGrowth.Marmon
open EtaleSiteComparison
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] (n : ℕ)
local notation "K" => Alg k
/-- Cyclicity from the affine chart and the arithmetic class of the rational
point give the required scalar on the polynomial model itself. -/
theorem ambientTopScalar_of_pointClass [NeZero (2 : K)] (d : ℕ)
    (p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
    (gen : ArithmeticPointGenerator (projToSpecCoeff k (d+1)) (K) 2 (d+1))
    (a : ℕ) :
    let X := AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (K) (d+1))
    let L := constantModuleSheaf (ZMod (2^(a+1))) X.smallEtaleTopology
    ∀ z : Ext L L (2*(d+1)), constantExtRestriction (ZMod (2^(a+1)))
      (ambientGeometricFrobenius (k := k) (d+1) p q) (2*(d+1)) z = (Fintype.card k)^(d+1) • z := by
  let D := d+1
  let f := projToSpecCoeff k D
  let h := ambientFieldSquare (k := k) D
  let E := h.isoPullback.hom
  let Y := fieldBaseChange (Over.mk f) (K)
  have : IsProper f := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k D
  have : SmoothOfRelativeDimension D f := smoothOfRelativeDimension_projToSpecCoeff k D
  have : SmoothOfRelativeDimension D (pullback.snd (Over.mk f).hom (specAlgebraMap k (K))) := inferInstanceAs
    (SmoothOfRelativeDimension D (pullback.snd f (specAlgebraMap k (K))))
  have : IrreducibleSpace (AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (K) D)) := irreducibleSpace_proj (K) D
  have : IrreducibleSpace Y := h.isoPullback.hom.surjective.irreducibleSpace h.isoPullback.hom.continuous
  let transport (t : ℕ) := AddEquiv.ofBijective (constantExtRestriction (ZMod (2^(t+1))) E (2*D))
    (finiteConstantRestriction_of_isIso E _ _)
  have act := topRestriction_of_pointGenerator f (K) 2 D p q card
    (isUnit_iff_ne_zero.mpr (NeZero.ne _)) (ambientProjectiveSection (k := k) D)
    (fun t ↦ ⟨(transport t).trans (projectiveSpace_topConstantExt (K) d t)⟩) gen a
  dsimp only
  intro z
  obtain ⟨y,rfl⟩ := (transport a).surjective z
  change constantExtRestriction _ _ _ (constantExtRestriction _ E _ y) = _
  rw [finiteConstantRestriction_naturality _ E _ _ (ambientFrobenius_fieldSquare (k := k) D p q card)]
  have scalar := congrArg (transport a) (act y)
  rw [← card, map_nsmul] at scalar
  exact scalar

/-- The single mod-two point-class theorem over the algebraic closure of
the ground field gives the finite Tate law in every ambient dimension. -/
theorem ambientFiniteTate_of_fieldPointClass [NeZero (2 : K)] (N p q : ℕ)
    [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
    (top : ArithmeticPointClassField (K) 2) : ambientFiniteTate (k := k) N p q := by
  apply ambientFiniteTate_of_topScalar (k := k) p q N
  intro d _ a
  let D := d+1
  let f := projToSpecCoeff k D
  have : IsProper f := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k D
  have : SmoothOfRelativeDimension D f := smoothOfRelativeDimension_projToSpecCoeff k D
  have : SmoothOfRelativeDimension D (pullback.snd (Over.mk f).hom (specAlgebraMap k (K))) :=
    inferInstanceAs (SmoothOfRelativeDimension D (pullback.snd f (specAlgebraMap k (K))))
  have : IrreducibleSpace (AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading (K) D)) :=
    irreducibleSpace_proj (K) D
  let e := (ambientFieldSquare (k := k) D).isoPullback
  have : IrreducibleSpace (fieldBaseChange (Over.mk f) (K)) :=
    e.hom.surjective.irreducibleSpace e.hom.continuous
  exact ambientTopScalar_of_pointClass (k := k) d p q card
    (arithmeticPointGenerator_of_field f (K) 2 D (isUnit_iff_ne_zero.mpr (NeZero.ne _)) top) a

end DimensionGrowth.Marmon
