/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionMaps
public import StacksFrontier.Algebra.Homology.DerivedCategory.TopTruncationExt
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FiniteComposition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.DenseOpenSmoothDuality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyConstantUnibranch

/-! The relative Gysin map on compact direct-image sheaves, from a purity
class of a smooth closed pair. The source is the compact direct image of
the actual section. Its comparison with compact cohomology on geometric
fibres uses the base change theorem for compact supports. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Stacks.EtaleCohomology
open Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "single" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "H" n:arg => DerivedCategory.Plus.homologyFunctor _ n
variable (Λ : Type) [CommRing Λ]

/-- A Yoneda class of degree `c` gives a map raising the degree by `c`
on the genuine relative compact cohomology sheaves. -/
def compactClassMap {X Y : Scheme.{0}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f))
    {A C : EtaleModules.{0,0} Λ X} {c : ℕ} (γ : Ext A C c) (q : ℤ) :
    (H q).obj ((derivedLowerShriek.{0,0} f j Λ).obj ((single).obj A)) ⟶
    (H ((c:ℤ)+q)).obj ((derivedLowerShriek.{0,0} f j Λ).obj ((single).obj C)) := by
  let R := derivedLowerShriek.{0,0} f j Λ ⋙ DerivedCategory.Plus.ι
  let a := R.map (Stacks.TopTruncationExt.extPlus γ) ≫ (R.commShiftIso (c:ℤ)).hom.app ((single).obj C)
  exact (DerivedCategory.homologyFunctor _ q).map a ≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso (c:ℤ) q ((c:ℤ)+q) rfl).hom.app _

variable {Z X Y : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (f : X ⟶ Y)
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [CompactSpace Y] [QuasiSeparatedSpace Y]
  (j : CompactificationOf (Over.mk f)) (jZ : CompactificationOf (Over.mk (i ≫ f)))

/-- The compact direct image through the closed immersion computes the
compact direct image of the original coefficient sheaf on the section. -/
theorem nonempty_compactClosedSingleIso (A : EtaleModules.{0,0} Λ Z)
    (tor : isTorsionPlus Λ Z ((single).obj A)) :
    Nonempty ((derivedLowerShriek.{0,0} (i ≫ f) jZ Λ).obj ((single).obj A) ≅
      (derivedLowerShriek.{0,0} f j Λ).obj ((single).obj ((etaleModuleDirectImage.{0,0} Λ i).obj A))) := by
  let e := (derivedLowerShriekCompDirectImageIsoOfIsFinite Λ i f j jZ).app ⟨(single).obj A,tor⟩
  obtain ⟨a⟩ := nonempty_derivedDirectImage_singleFunctor_iso_of_isIntegralHom i Λ A
  exact ⟨e ≪≫ (derivedLowerShriek.{0,0} f j Λ).mapIso a⟩

/-- Gysin on the total family's compact cohomology sheaves; it is the map
induced by the class, after the finite-composition identification of its
source. -/
def relativeGysinMap {A : EtaleModules.{0,0} Λ Z} (tor : isTorsionPlus Λ Z ((single).obj A))
    {C : EtaleModules.{0,0} Λ X} {c : ℕ} (γ : Ext ((etaleModuleDirectImage.{0,0} Λ i).obj A) C c) (q : ℤ) :
    (H q).obj ((derivedLowerShriek.{0,0} (i ≫ f) jZ Λ).obj ((single).obj A)) ⟶
    (H ((c:ℤ)+q)).obj ((derivedLowerShriek.{0,0} f j Λ).obj ((single).obj C)) :=
  ((H q).mapIso (nonempty_compactClosedSingleIso Λ i f j jZ A tor).some).hom ≫ compactClassMap Λ f j γ q

/-- An actual degree-two class on the total smooth universal hyperplane
and its ambient family exists over an algebraically closed field of odd
characteristic. -/
theorem exists_binary_divisor_class {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    (p : X ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension (d+1) p]
    [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z] :
    ∃ γ : Ext ((etaleModuleDirectImage.{0,0} (ZMod 2) i).obj (unitSheaf (X := Z) 2))
      (unitSheaf (X := X) 2) 2, IsPurityClass i _ γ :=
  Purity.exists_isPurityClass_of_smooth K 2 (NeZero.ne (2:K)).isUnit X Z p i d 1

end DimensionGrowth.BettiPhaseGraph.GenericFlag
