/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceModules
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierClosedTransform
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.DenseSubsiteFiniteType
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperProjectionFormula.RingedBaseChangeComparison

/-! Finite locally constant compact direct images on charts that factor
as a finite universal homeomorphism followed by a finite étale morphism. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ] {X Y Z : Scheme.{0}}

/-- Topological invariance transports the actual finite-type local
trivializations through a universal homeomorphism on the full small sites. -/
theorem radicialDirectImage_lisse (r : X ⟶ Y) [UniversalHomeomorphism r]
    (F : EtaleModules.{0,0} Λ X) :
    IsFiniteTypeLocallyConstant Λ Y.smallEtaleTopology ((etaleModuleDirectImage.{0,0} Λ r).obj F) ↔
      IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology F := by
  have := isDenseSubsite_of_universalHomeomorphism r
  have := smallEtaleBaseChange_faithful_of_universalHomeomorphism r
  exact isFiniteTypeLocallyConstantModuleSheaf_sheafPushforwardContinuous_iff.{0,1,0,0}
    Y.smallEtaleTopology X.smallEtaleTopology (Stacks.EtaleCohomology.smallEtaleBaseChange r) Λ F

/-- A finite étale direct image after a universal homeomorphism
preserves the same finite-type local system. -/
theorem radicialEtaleDirectImage_lisse (r : X ⟶ Y) [UniversalHomeomorphism r]
    (e : Y ⟶ Z) [IsFinite e] [Etale e] (F : EtaleModules.{0,0} Λ X)
    (lisse : IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology F) :
    IsFiniteTypeLocallyConstant Λ Z.smallEtaleTopology
      ((etaleModuleDirectImage.{0,0} Λ (r ≫ e)).obj F) :=
  isFiniteTypeLocallyConstant_congr _ Λ ((etaleModuleDirectImageCompIso Λ r e).app F)
    (isFiniteTypeLocallyConstant_finiteEtalePushforward_modules.{0,0,0} e Λ _
      ((radicialDirectImage_lisse Λ r F).mpr lisse))

/-- On a given finite radicial–étale chart, all compact cohomology lies
in degree zero and its sheaf is finite-type locally constant. -/
theorem finiteRadicialEtaleCompact_lisse (r : X ⟶ Y) [IsFinite r] [UniversalHomeomorphism r]
    (e : Y ⟶ Z) [IsFinite e] [Etale e] (F : EtaleModules.{0,0} Λ X)
    (lisse : IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology F) :
    let C := (derivedLowerShriek.{0,0} (r ≫ e) (CompactificationOf.ofProper (r ≫ e)) Λ).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)
    IsFiniteTypeLocallyConstant Λ Z.smallEtaleTopology ((DerivedCategory.Plus.homologyFunctor _ 0).obj C) ∧
      ∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj C) := by
  let p := etaleModuleDirectImage.{0,0} Λ (r ≫ e)
  let E := (derivedLowerShriekOfProperIso Λ (r ≫ e)).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F) ≪≫
    ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso p 0).app F).symm
  refine ⟨?_,fun i hi ↦ ?_⟩
  · exact isFiniteTypeLocallyConstant_congr _ Λ
      ((DerivedCategory.Plus.homologyFunctor _ 0).mapIso E ≪≫
        Stacks.DerivedCategoryPlus.homologySingleFunctorIso 0 _).symm
      (radicialEtaleDirectImage_lisse Λ r e F lisse)
  · apply IsZero.of_iso _ ((DerivedCategory.Plus.homologyFunctor _ i).mapIso E)
    change IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (p.obj F)))
    rcases lt_or_gt_of_ne hi with lo|high
    · exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i lo
    · exact DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i high

end DimensionGrowth.Fourier
