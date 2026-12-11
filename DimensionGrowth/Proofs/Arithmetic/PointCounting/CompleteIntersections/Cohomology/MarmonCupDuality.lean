/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLevelPairing
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonConstantModuleDegreeZero
public import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.WayOutPairing
import StacksFrontier.Algebra.Module.Injective.ZModCharacters
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LAdicFrobeniusLevel
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-! Finite Poincaré traces of the constant sheaf on the geometric fibre and
their pairings on the finite levels of the original proper compact tower. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius

namespace DimensionGrowth.Marmon

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

local notation "unitOn[" Y "," a "]" => constantModuleSheaf (ZMod (2^(a+1))) (Y : Scheme.{0}).smallEtaleTopology

/-- One top-degree trace at each precision induces the Poincaré pairings
in all complementary degrees. The specified endomorphism acts on top
cohomology by the same integer at all precisions. -/
def ConstantCupDuality (Y : Scheme.{0}) (g : Y ⟶ Y) (degree multiplier : ℕ) : Prop :=
  ∀ a : ℕ, ∃ tr : Ext unitOn[Y, a] unitOn[Y, a] degree →+ ZMod (2^(a+1)),
    Ext.IsDualityPerfect unitOn[Y, a] unitOn[Y, a] degree tr unitOn[Y, a] ∧
    ∀ z, constantExtRestriction (ZMod (2^(a+1))) g degree z = multiplier • z

/-- Restriction respects the Yoneda product. Thus the native finite
Poincaré trace and the action on its top degree give both nondegeneracy
and the Frobenius multiplier on the actual compact cohomology groups. -/
theorem constantLevelPairings_of_cupDuality (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj]
    {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [IsProper f]
    (K : Type) [Field K] [Algebra k K] (p q : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^q) (degree hi lo multiplier : ℕ) (degrees : hi + lo = degree)
    (cup : ConstantCupDuality (fieldBaseChange (Over.mk f) K)
      (geometricFrobeniusBaseChange (Over.mk f) K p q card) degree multiplier) :
    ConstantLevelPairings B X f K p q card hi lo multiplier := by
  intro a
  obtain ⟨tr, perfect, top⟩ := cup a
  obtain ⟨eh, hhigh⟩ := LAdicSheaf.exists_addEquiv_constantLevel_frobenius B X 2 f K p q card hi a
  obtain ⟨el, hlow⟩ := LAdicSheaf.exists_addEquiv_constantLevel_frobenius B X 2 f K p q card lo a
  let form := Ext.dualityPairing _ _ degree tr unitOn[fieldBaseChange (Over.mk f) K, a] degrees
  let pair := (form.compl₂ el.toAddMonoidHom).comp eh.toAddMonoidHom
  refine ⟨pair, ?_, ?_, ?_⟩
  · intro v hyp
    apply eh.injective
    rw [map_zero]
    apply (perfect hi lo degrees).1
    ext z
    obtain ⟨w, rfl⟩ := el.surjective z
    change form (eh v) (el w) = form 0 (el w)
    rw [map_zero, AddMonoidHom.zero_apply]
    exact hyp w
  · intro w hyp
    apply el.injective
    rw [map_zero]
    by_contra ne
    obtain ⟨χ, hχ⟩ := Ext.exists_addMonoidHom_zmodPow_apply_ne_zero (p := 2) (m := a+1) ne
    obtain ⟨x, hx⟩ := (perfect hi lo degrees).2 χ
    obtain ⟨v, rfl⟩ := eh.surjective x
    exact hχ ((congrArg (fun u => DFunLike.coe u (el w)) hx).symm.trans (hyp v))
  · intro v w
    change tr ((eh _).comp (el _) degrees) = (multiplier : ZMod (2^(a+1))) * tr ((eh v).comp (el w) degrees)
    rw [hhigh, hlow, ← constantExtRestriction_comp, top, map_nsmul, nsmul_eq_mul]

end DimensionGrowth.Marmon
