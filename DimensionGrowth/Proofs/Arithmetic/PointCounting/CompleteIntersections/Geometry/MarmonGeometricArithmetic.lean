/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticInputOfDualityAndWeights
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricTopCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SmoothProperPoincareDuality
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticInputOfDualityAndWeights
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveOpenTrace
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticPointGenerator

/-! Finite-coefficient arithmetic consequences of the geometric point class and the top group. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- For projective space over an odd finite field, Frobenius acts by
the Tate scalar in every even degree at every binary precision. -/
theorem ambientFiniteTate_geometric {k : Type} [Field k] [Fintype k] [NeZero (2 : Alg k)]
    (N p q : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q) :
    ambientFiniteTate (k := k) N p q :=
  ambientFiniteTate_of_fieldPointClass N p q card (geometricBinaryPointClass (Alg k))

/-- On a pointed proper scheme with smooth connected geometric fibre,
geometric Frobenius acts on its top group by the residue cardinality to the dimension. -/
theorem geometricTopFrobenius {k : Type} [Field k] [Fintype k] {K : Type}
    [Field K] [Algebra k K] [IsAlgClosed K] [NeZero (2 : K)]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f] (d p q : ℕ)
    [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
    [SmoothOfRelativeDimension d (pullback.snd (Over.mk f).hom (specAlgebraMap k K))]
    [ConnectedSpace (fieldBaseChange (Over.mk f) K)]
    (pt : ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _) (a : ℕ) :
    let U := constantModuleSheaf (ZMod (2^(a+1))) (fieldBaseChange (Over.mk f) K).smallEtaleTopology
    ∀ z : Ext U U (2*d), constantExtRestriction _ (geometricFrobeniusBaseChange (Over.mk f) K p q card)
      (2*d) z = (Fintype.card k)^d • z := by
  let g := pullback.snd (Over.mk f).hom (specAlgebraMap k K)
  have : IsProper g := inferInstanceAs (IsProper (pullback.snd f (specAlgebraMap k K)))
  have unit : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  rw [card]
  exact topRestriction_of_pointGenerator f K 2 d p q card unit pt
    (fun t ↦ geometricTopCyclic g d t)
    (arithmeticPointGenerator_of_field f K 2 d unit (geometricBinaryPointClass K)) a

/-- The point and top-group conditions in Marmon's arithmetic family follow
over every geometric field. The remaining inputs are binary duality and Weil II. -/
theorem arithmeticFamilyInput_of_geometricDuality_weights (ι : ℚ_[2] →+* ℂ)
    (core : ∀ (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)], PoincareDualityCore 2 K)
    (weights : ProperArithmeticWeights ι) : ArithmeticFamilyInput ι := by
  apply arithmeticFamilyInput_of_duality_weights ι _ _ weights
  · intro K _ _ _
    exact ⟨core K, geometricBinaryPointClass K⟩
  · intro K _ _ _ Y f _ d _ _ a
    exact geometricTopCyclic f d a

end DimensionGrowth.Marmon
