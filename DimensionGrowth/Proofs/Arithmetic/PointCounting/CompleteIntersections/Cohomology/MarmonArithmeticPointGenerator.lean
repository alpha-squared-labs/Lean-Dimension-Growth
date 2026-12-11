/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CupProductRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldBaseChangeFrobenius
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.KummerFlagPurityProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.KummerPointClassLevelSquare
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.KummerPointClassReduction

/-! Kummer's arithmetic point class and its action on finite top cohomology. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (kbar : Type u) [Field kbar] [Algebra k kbar] (ℓ d : ℕ)

/-- The Kummer class of every pointed étale coordinate chart is primitive
in the top group at every finite precision. -/
def ArithmeticPointGenerator : Prop := RationalPointKummerClassNondivisible f kbar ℓ d

theorem topRestriction_of_pointGenerator [Fintype k] [IsAlgClosed kbar]
    [Fact ℓ.Prime] [QuasiCompact f] [IsSeparated f] (p q : ℕ) [Fact p.Prime] [CharP k p]
    (hcard : Fintype.card k = p ^ q)
    [SmoothOfRelativeDimension d (pullback.snd (Over.mk f).hom (specAlgebraMap k kbar))]
    [ConnectedSpace (fieldBaseChange (Over.mk f) kbar)] (hℓ : IsUnit (ℓ : kbar))
    (hpt : ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _)
    (hcount : ∀ m : ℕ, Nonempty (Ext (constantModuleSheaf (ZMod (ℓ^(m+1))) (fieldBaseChange (Over.mk f) kbar).smallEtaleTopology) (constantModuleSheaf (ZMod (ℓ^(m+1))) (fieldBaseChange (Over.mk f) kbar).smallEtaleTopology) (2 * d) ≃+ ZMod (ℓ ^ (m + 1))))
    (hgen : ArithmeticPointGenerator f kbar ℓ d) :
    ∀ (n : ℕ) (z : Ext (Stacks.Cohomology.GlobalSections.constantModuleSheaf
        (ZMod (ℓ ^ (n + 1))) (fieldBaseChange (Over.mk f) kbar).smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf (ZMod (ℓ ^ (n + 1)))
          (fieldBaseChange (Over.mk f) kbar).smallEtaleTopology) (2 * d)),
      constantExtRestriction (ZMod (ℓ ^ (n + 1)))
        (geometricFrobeniusBaseChange (Over.mk f) kbar p q hcard) (2 * d) z =
          ((p ^ q) ^ d : ℕ) • z :=
  constantExtRestriction_geometricFrobeniusBaseChange_top f kbar ℓ d p q hcard hℓ hpt hcount hgen

/-- The mod-ℓ compact trace with point generator over the geometric field. -/
def ArithmeticPointClassField (K : Type u) [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  TopCohomologyPointClass ℓ K

theorem arithmeticPointGenerator_of_field [IsAlgClosed kbar] [Fact ℓ.Prime] [IsProper f]
    [SmoothOfRelativeDimension d (pullback.snd (Over.mk f).hom (specAlgebraMap k kbar))]
    [ConnectedSpace (fieldBaseChange (Over.mk f) kbar)] (unit : IsUnit (ℓ : kbar))
    (top : ArithmeticPointClassField kbar ℓ) : ArithmeticPointGenerator f kbar ℓ d :=
  rationalPointKummerClassNondivisible_of_kummerFlagPurity f kbar ℓ d unit top
    (KummerFlag.kummerFlagPurity kbar ℓ) (KummerFlag.kummerPointClassLevelReduction_of_reductionSquare _ _
      (KummerFlag.kummerPointClassReductionSquare _ _))

end DimensionGrowth.Marmon
