/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionLocalization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformFiniteStalks
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowSerreImage
import Mathlib.AlgebraicGeometry.Noetherian

/-! Constructibility of the relative coefficient complex on the complement
of a smooth hyperplane. This uses the actual Gysin triangle of the lisse
residue sheaf on the total space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Z U : Scheme.{0}} (b : U ⟶ X) [IsOpenImmersion b]
    (i : Z ⟶ X) [IsClosedImmersion i] (ranges : Set.range b.base = (Set.range i.base)ᶜ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)]
    (p : X ⟶ Spec (.of Ω)) (d : ℕ) [SmoothOfRelativeDimension (d+1) p]
    [SmoothOfRelativeDimension d (i ≫ p)] [CompactSpace Z] [noeth : IsNoetherian X]
local notation "R" => ZMod 2
local notation "S" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)

abbrev binaryComplementComplex (F : EtaleModules.{0,0} (R) X) :=
  (etaleModuleDirectImage.{0,0} (R) b).rightDerivedFunctorPlus.obj
    ((S).obj ((etaleModuleRestriction.{0,0} (R) b).obj F))

include i ranges p d noeth in
theorem binaryComplementComplex_constructible (F : EtaleModules.{0,0} (R) X)
    (lisse : Stacks.ConstantSheaf.IsLocallyConstantWith (R) X.smallEtaleTopology
      (fun E ↦ Module.Free (R) E ∧ Module.Finite (R) E) F) :
    IsConstructibleEtaleComplex (R) (binaryComplementComplex b F).obj := by
  let P := IsConstructibleEtaleModule (X:=X) (R)
  let D := DerivedCategoryB.derivedCategoryB P
  have hP := WeakSerre.isWeakSerre_of_isWeakSerreClass P
  let : D.IsStableUnderShift ℤ := DerivedCategoryB.derivedCategoryB_isStableUnderShift P hP
  let : D.IsClosedUnderIsomorphisms := DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms P hP
  have hF : P F := isConstructibleEtaleModule_of_isFiniteTypeLocallyConstant (R)
    (isFiniteTypeLocallyConstant_of_isLocallyConstantWith F lisse)
  let A := (etaleModuleDirectImage.{0,0} (R) i).obj ((etaleModuleInverseImage.{0,0} (R) i).obj F)
  have : IsLocallyNoetherian X := noeth.toIsLocallyNoetherian
  have : QuasiSeparatedSpace X := IsLocallyNoetherian.quasiSeparatedSpace (X:=X)
  have hA : P A := isConstructibleEtaleModule_etaleModuleDirectImage_of_isClosedImmersion (R) i
    (TopologicalSpace.NoetherianSpace.isCompact _) _ (isConstructibleEtaleModule_etaleModuleInverseImage (R) i F hF)
  obtain ⟨σ,u,v,dist⟩ := exists_smoothDivisorGysinTriangle b i ranges p d F lisse
  let T := (DerivedCategory.Plus.ι).mapTriangle.obj (Triangle.mk (Stacks.TopTruncationExt.extPlus σ) u v)
  have hT : T ∈ distTriang _ := DerivedCategory.Plus.ι.map_distinguished _ dist
  have singleMem (E : EtaleModules.{0,0} (R) X) (e : P E) : D (((S).obj E).obj) :=
    D.prop_of_iso ((DerivedCategory.Plus.singleFunctorιIso _ 0).app E).symm
      (DerivedCategoryB.derivedCategoryBPlus_singleFunctor_obj P hP E e).2
  have shifted (K : DerivedCategory.Plus (EtaleModules.{0,0} (R) X)) (n : ℤ) (hK : D K.obj) :
      D ((K⟦n⟧).obj) :=
    D.prop_of_iso ((DerivedCategory.Plus.ι.commShiftIso n).app K).symm (D.le_shift n _ hK)
  have h := DerivedCategoryB.derivedCategoryB_mem_obj₂_of_distinguished P hP T.rotate (rot_of_distTriang T hT)
    (shifted _ 2 (singleMem F hF))
    (D.le_shift (1:ℤ) _ (singleMem A hA))
  exact (D.prop_shift_iff_of_isStableUnderShift _ (2:ℤ)).1 (D.prop_of_iso
    ((DerivedCategory.Plus.ι.commShiftIso (2:ℤ)).app (binaryComplementComplex b F)) h)

end DimensionGrowth.BettiPhaseGraph.GenericFlag
