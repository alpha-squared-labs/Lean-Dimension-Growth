/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantFrobeniusZero
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantTowerFibre
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonCyclicTower
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LAdicFrobeniusLevel

/-! Finite-coefficient tests for Tate degrees on the rational constant tower. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Module
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.InverseSystem StacksDraft.Perfect
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [IsProper f]
    (K : Type) [Field K] [Algebra k K] (p q : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^q)
local notation "j" => CompactificationOf.ofProper f
local notation "line" => LAdicSheaf.constantSystem B X 2
local notation "Y" => fieldBaseChange (Over.mk f) K
local notation "g" => geometricFrobeniusBaseChange (Over.mk f) K p q card
local notation "U_" a => Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (2^((a : ℕ)+1))) (Y).smallEtaleTopology
local notation "V" i => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f (j) K (line) (i : ℤ)
local notation "Fr" i => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X 2 f (j) K p q card (line) (i : ℤ)

/-- A single integer acting on every finite ordinary cohomology group acts by the same
scalar on rational geometric compact cohomology. -/
theorem properConstantRationalScalar (i c : ℕ)
    (act : ∀ (a : ℕ) (z : Ext (U_ a) (U_ a) i),
      constantExtRestriction (ZMod (2^(a+1))) (g) i z = c • z) :
    (Fr i) = c • 𝟙 _ := by
  have integral : LAdicSheaf.geometricCompactlySupportedFrobenius B X 2 f (j) K p q card
      (line) (i : ℤ) = c • 𝟙 _ := by
    refine limit.hom_ext fun a ↦ ?_
    change _ ≫ LAdicSheaf.geometricCompactlySupportedCohomologyπ B X 2 f _ K _ _ a.unop =
      _ ≫ LAdicSheaf.geometricCompactlySupportedCohomologyπ B X 2 f _ K _ _ a.unop
    rw [LAdicSheaf.geometricCompactlySupportedFrobenius_π B X 2 f (j) K p q card (line) (i : ℤ) a.unop,
      Preadditive.nsmul_comp, Category.id_comp]
    obtain ⟨e, equivariant⟩ := LAdicSheaf.exists_addEquiv_constantLevel_frobenius B X 2 f K p q card i a.unop
    ext x
    apply e.injective
    exact (equivariant _).trans ((act _ _).trans (map_nsmul e c _).symm)
  change (ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])).map
    (LAdicSheaf.geometricCompactlySupportedFrobenius B X 2 f (j) K p q card (line) (i : ℤ)) = _
  rw [integral, CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
  rfl

/-- Perfection of the geometric compact complexes of the proper constant tower. -/
abbrev properConstantPerfect : Prop := ∀ a : ℕ, IsPerfect (DerivedCategory.Plus.ι.obj
  (compactSupportFrobeniusCohomology (ZMod (2^(a+1))) f (CompactificationOf.ofProper f) K
    (LAdicSheaf.levelComplex B X 2 (LAdicSheaf.constantSystem B X 2) a)))
variable (perfect : properConstantPerfect B X f K)
local notation "T" => LAdicSheaf.geometricPerfectTower B X 2 f (j) K p q card (line)
  (constantTowerLevel_powExact B X) perfect

include p q card perfect in
/-- Ordinary Yoneda cohomology with finite coefficients computes every
level of the perfect tower, in every nonnegative degree. -/
theorem properConstantTower_ext (i a : ℕ) :
    Nonempty (levelCohomology (T) (i : ℤ) a ≃+ Ext (U_ a) (U_ a) i) := by
  let iso := LAdicSheaf.geometricLevelCohomologyIso B X 2 f (j) K p q card (line)
    (constantTowerLevel_powExact B X) perfect (i : ℤ) a
  obtain ⟨e,_⟩ := LAdicSheaf.exists_addEquiv_constantLevel_frobenius B X 2 f K p q card i a
  exact ⟨iso.symm.toLinearEquiv.toAddEquiv.trans e⟩

include p q card perfect in
/-- Cyclicity of full order at each precision gives rational rank one. -/
theorem properConstantRationalRank_of_cyclicExt (i : ℕ)
    (cyclic : ∀ a : ℕ, Nonempty (Ext (U_ a) (U_ a) i ≃+ ZMod (2^(a+1)))) :
    finrank ℚ_[2] (V i) = 1 := by
  let e := geometricTowerRationalIso B X f (j) K p q card (line)
    (constantTowerLevel_powExact B X) perfect (i : ℤ)
  apply e.toLinearEquiv.finrank_eq.trans (perfectTower_rationalRank_of_cyclicLevels (T) _ ?_)
  exact fun a ↦ ⟨(properConstantTower_ext B X f K p q card perfect i a).some.trans (cyclic a).some⟩
include p q card perfect in
/-- Vanishing at the first binary level implies rational vanishing in the
same degree of the geometric compact cohomology. -/
theorem properConstantRationalVanish_of_binaryExt (i : ℕ)
    (vanish : Subsingleton (Ext (U_ 0) (U_ 0) i)) : Subsingleton (V i) := by
  let e := geometricTowerRationalIso B X f (j) K p q card (line)
    (constantTowerLevel_powExact B X) perfect (i : ℤ)
  have := finite_limitCohomology (T) (i : ℤ)
  let : Module.Finite ℚ_[2] (V i) := Module.Finite.equiv e.toLinearEquiv.symm
  have := (properConstantTower_ext B X f K p q card perfect i 0).some.injective.subsingleton
  apply (Module.finrank_zero_iff (R := ℚ_[2])).mp
  rw [e.toLinearEquiv.finrank_eq]
  exact Nat.eq_zero_of_le_zero ((perfectTower_rationalRank_le_binary (T) (i : ℤ)).trans_eq
    finrank_zero_of_subsingleton)

end DimensionGrowth.Marmon
