/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionLocalization
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionGysin
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray

/-! The compact Gysin surjection on a smooth geometric section from
vanishing of the compact cohomology of its actual open complement complex. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated
open Stacks.EtaleCohomology Stacks.TopTruncationExt
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "M" A:arg Y:arg => EtaleModules.{0,0} A Y
local notation "S" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "res" Λ:arg j:arg => etaleModuleRestriction.{0,0} Λ j
local notation "D" Λ:arg j:arg => etaleModuleDirectImage.{0,0} Λ j
local notation "I" Λ:arg j:arg => etaleModuleInverseImage.{0,0} Λ j
local notation "H" q:arg => DerivedCategory.Plus.homologyFunctor _ q

/-- A single class gives a surjection at every degree where the cohomology
of the shifted open term vanishes. This concerns the compact direct images
of the section and ambient scheme in their own compactifications. -/
theorem exists_epi_relativeGysinMap {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {X U Z Y : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (b : U ⟶ X) [IsOpenImmersion b]
    (hbi : Set.range b.base = (Set.range i.base)ᶜ) (p : X ⟶ Spec (.of Ω)) (d : ℕ)
    [SmoothOfRelativeDimension (d+1) p] [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z]
    (N : ℕ) (hN : IsUnit (N:Ω)) (F : M (ZMod N) X)
    (hf : Stacks.ConstantSheaf.IsLocallyConstantWith (ZMod N) X.smallEtaleTopology
      (fun E ↦ Module.Free (ZMod N) E ∧ Module.Finite (ZMod N) E) F)
    (f : X ⟶ Y) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (j : CompactificationOf (Over.mk f)) (jZ : CompactificationOf (Over.mk (i ≫ f))) :
    let A := (I (ZMod N) i).obj F
    let V := (D (ZMod N) b).rightDerivedFunctorPlus.obj ((S).obj ((res (ZMod N) b).obj F))
    ∃ σ : Ext ((D (ZMod N) i).obj A) F 2,
      ∀ (tor : isTorsionPlus (ZMod N) Z ((S).obj A)) (q : ℤ),
        IsZero ((H (2+q)).obj ((derivedLowerShriek.{0,0} f j (ZMod N)).obj V)) →
        Epi (relativeGysinMap (ZMod N) i f j jZ tor σ q) := by
  let Λ := ZMod N
  let R := derivedLowerShriek.{0,0} f j Λ ⋙ DerivedCategory.Plus.ι
  let V := (D Λ b).rightDerivedFunctorPlus.obj ((S).obj ((res Λ b).obj F))
  obtain ⟨σ,u,v,hT⟩ := exists_smoothDivisorGysinTriangleModulus b i hbi N hN p d F hf
  let T := Triangle.mk (extPlus σ) u v
  refine ⟨σ,fun tor q hz ↦ ?_⟩
  let Hq := DerivedCategory.homologyFunctor (M Λ Y) q
  have z : IsZero (Hq.obj (R.obj (V⟦(2:ℤ)⟧))) :=
    hz.of_iso (Hq.mapIso ((R.commShiftIso (2:ℤ)).app V) ≪≫
      ((DerivedCategory.homologyFunctor _ 0).shiftIso (2:ℤ) q (2+q) rfl).app (R.obj V))
  have e : Epi (Hq.map (R.map (extPlus σ))) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff (R.mapTriangle.obj T)
      (R.map_distinguished T hT) q).2 (z.eq_of_tgt _ _)
  dsimp only [relativeGysinMap,compactClassMap]
  rw [Functor.map_comp]
  infer_instance

end DimensionGrowth.BettiPhaseGraph.GenericFlag
