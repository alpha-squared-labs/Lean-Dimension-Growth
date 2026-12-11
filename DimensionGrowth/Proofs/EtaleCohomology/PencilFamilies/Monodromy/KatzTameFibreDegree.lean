/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteOverFieldStalks
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.FibreDegreeFinrank
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The degree budget at the single possible branch point in the Katz
geometric monodromy argument, using the actual scheme fibre lengths. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The sum of the local lengths of a finite scheme over an algebraically
closed field is its degree, including nonreduced fibres. -/
theorem geometricFiniteScheme_degree (K : Type) [Field K] [IsAlgClosed K] {V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [IsFinite g] (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank g d] :
    ∑ᶠ z : V, (Module.length (V.presheaf.stalk z) (V.presheaf.stalk z)).toNat = d := by
  let := ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop).hom.toAlgebra
  rw [← (isFiniteLocallyFreeOfRank_iff_finrank_eq g d).mp inferInstance,
    finrank_globalSections_eq_finsum_finrank_stalk K g]
  apply finsum_congr
  intro z
  let := ((V.presheaf.germ ⊤ z (by simp)).hom.comp ((Scheme.ΓSpecIso (.of K)).inv ≫ g.appTop).hom).toAlgebra
  let A := V.presheaf.stalk z
  have : Module.Finite K A := finite_stalk_of_isFinite_over_field K g z
  let e := AlgEquiv.ofBijective (Algebra.ofId K (IsLocalRing.ResidueField A))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have rank : Module.finrank K (IsLocalRing.ResidueField A) = 1 := e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self K)
  exact ((finrank_stalk_eq_length_mul_finrank_residueField K g z).trans (by rw [rank,mul_one])).symm

/-- At a geometric point of a finite locally free cover, the finite sum
of the actual multiplicities of the scheme fibre is the degree. -/
theorem geometricFiniteFibre_totalLength {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d] (y : Y) [IsAlgClosed (Y.residueField y)] :
    ∑ᶠ z : f.fiber y, (Module.length ((f.fiber y).presheaf.stalk z) ((f.fiber y).presheaf.stalk z)).toNat = d := by
  have : IsFinite (f.fiberToSpecResidueField y) := MorphismProperty.of_isPullback (P := @IsFinite)
    (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)) ‹_›
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField y) d :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback (IsPullback.of_hasPullback f (Y.fromSpecResidueField y))
  exact geometricFiniteScheme_degree (Y.residueField y) (f.fiberToSpecResidueField y) d

/-- Subtracting one at each point of a nonempty geometric fibre gives
the strict degree bound needed for a single tame branch point. -/
theorem geometricFiniteFibre_tameSum_lt {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d] (y : Y) [IsAlgClosed (Y.residueField y)] [Nonempty (f.fiber y)] :
    ∑ᶠ z : f.fiber y, ((Module.length ((f.fiber y).presheaf.stalk z) ((f.fiber y).presheaf.stalk z)).toNat - 1) < d := by
  classical
  let V := f.fiber y
  let g := f.fiberToSpecResidueField y
  have : IsFinite g := MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)) ‹_›
  let := Fintype.ofFinite (f.fiber y)
  rw [← geometricFiniteFibre_totalLength f d y, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  apply Finset.sum_lt_sum (fun _ _ ↦ Nat.sub_le _ _)
  obtain ⟨z⟩ := ‹Nonempty (f.fiber y)›
  refine ⟨z,Finset.mem_univ _,?_⟩
  let R := V.presheaf.stalk z
  let : Algebra (Y.residueField y) R := ((V.presheaf.germ ⊤ z (by simp)).hom.comp
    ((Scheme.ΓSpecIso (Y.residueField y)).inv ≫ g.appTop).hom).toAlgebra
  have : Module.Finite (Y.residueField y) R := finite_stalk_of_isFinite_over_field _ g z
  have : IsArtinianRing R := IsArtinianRing.of_finite (Y.residueField y) R
  have : IsNoetherianRing R := IsNoetherianRing.of_finite (Y.residueField y) R
  have len : Module.length R R ≠ ⊤ := Module.length_ne_top
  have pos : Module.length R R ≠ 0 := fun e ↦ not_nontrivial_iff_subsingleton.mpr (Module.length_eq_zero_iff.mp e) inferInstance
  have : 0 < (Module.length R R).toNat := ENat.toNat_pos pos len
  exact Nat.sub_lt this Nat.one_pos
end DimensionGrowth.Katz
