/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveConstantTower
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantModuleDegreeZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LAdicFrobeniusLevel

/-! Frobenius on zeroth compact cohomology for a geometrically
irreducible proper scheme, at finite precision and on the rational limit. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
section Frobenius
attribute [local instance] SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable (B : BigEtaleSite.{0}) (Z : B.Scheme) [IsNoetherian Z.obj]
    {k : Type} [Field k] [Fintype k] (f : Z.obj ⟶ Spec (.of k)) [IsProper f]
    (K : Type) [Field K] [Algebra k K] [irreducible : IrreducibleSpace (fieldBaseChange (Over.mk f) K)]
    (ℓ p q : ℕ) [Fact ℓ.Prime] [Fact p.Prime] [CharP k p] (card : Fintype.card k = p^q)
include irreducible
local notation "properModel" => CompactificationOf.ofProper f
local notation "constantLine" => LAdicSheaf.constantSystem B Z ℓ

/-- At each finite coefficient level the canonical Frobenius on the original
zeroth compact group is the identity. -/
theorem properConstantFrobeniusZero_level (n : ℕ)
    (x : (geometricCompactSupportPadicCohomology B Z ℓ f (properModel) K 0).obj
      (LAdicSheaf.padicLevel B Z ℓ (constantLine) n)) :
    (canonicalCompactSupportFrobeniusGroup.{0,0} ℤ_[ℓ] f (properModel) K p q card
      ((padicCoefficientComplex B Z ℓ).obj (LAdicSheaf.padicLevel B Z ℓ (constantLine) n)) 0).hom x = x := by
  obtain ⟨Φ, hΦ⟩ := LAdicSheaf.exists_addEquiv_constantLevel_frobenius B Z ℓ f K p q card 0 n
  exact Φ.injective ((hΦ x).trans (constantModuleDegreeZero_selfMap
    (fieldBaseChange (Over.mk f) K) (ℓ^(n+1))
    (geometricFrobeniusBaseChange (Over.mk f) K p q card) (Φ x)))

/-- Frobenius acts trivially on the zeroth rational compact group of the
constant tower on a proper scheme with irreducible geometric fibre. -/
theorem properRationalFrobeniusZero :
    LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B Z ℓ f (properModel) K
      p q card (constantLine) 0 = 𝟙 _ := by
  have integral : LAdicSheaf.geometricCompactlySupportedFrobenius B Z ℓ f (properModel) K
      p q card (constantLine) 0 = 𝟙 _ := by
    refine limit.hom_ext fun n ↦ ?_
    change _ ≫ LAdicSheaf.geometricCompactlySupportedCohomologyπ B Z ℓ f _ K _ _ n.unop =
      _ ≫ LAdicSheaf.geometricCompactlySupportedCohomologyπ B Z ℓ f _ K _ _ n.unop
    rw [LAdicSheaf.geometricCompactlySupportedFrobenius_π B Z ℓ f (properModel) K p q card
      (constantLine) 0 n.unop]
    ext x
    exact properConstantFrobeniusZero_level B Z f K ℓ p q card n.unop _
  change (ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[ℓ] ℚ_[ℓ])).map
    (LAdicSheaf.geometricCompactlySupportedFrobenius B Z ℓ f (properModel) K
      p q card (constantLine) 0) = _
  rw [integral, CategoryTheory.Functor.map_id]
  rfl

end Frobenius

end DimensionGrowth.Marmon
