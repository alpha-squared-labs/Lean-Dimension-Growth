/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualPhaseIntegral
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilSmoothProperBoundary

/-! Compact integration on the original parameter base from the punctured
phase line and its closed divisor, keeping the connecting maps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits hasSheafify_etaleModules_fourierKernel
  etaleModuleRestriction_preservesFiniteLimits etaleModuleRestriction_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ]
    {X S U Z : Scheme.{0}} (f : X ⟶ S) [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (u : U ⟶ X) [IsOpenImmersion u] (v : Z ⟶ X) [IsClosedImmersion v]
    (outside : Set.range u.base = (Set.range v.base)ᶜ) (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X))
local notation "P" => IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} S.smallEtaleTopology Λ
local notation "A" => (derivedLowerShriek.{0,0} (u ≫ f) (j.restrictOpen u) Λ).obj
  ((etaleModuleRestriction.{0,0} Λ u).mapDerivedCategoryPlus.obj K)
local notation "E" => (derivedLowerShriek.{0,0} f j Λ).obj K
local notation "C" => (derivedLowerShriek.{0,0} (v ≫ f) (j.restrictClosed v) Λ).obj
  ((etaleModuleInverseImage.{0,0} Λ v).mapDerivedCategoryPlus.obj K)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ S) i
include outside in
/-- Degree i of the total integral is lisse if the punctured integral is
lisse in degrees i,i+1 and the boundary integral in degrees i-1,i. -/
theorem residualIntegral_of_openClosed (i : ℤ)
    (cl : P ((H (i-1)).obj C)) (op : P ((H i).obj A))
    (cr : P ((H i).obj C)) (on : P ((H (i+1)).obj A)) : P ((H i).obj E) := by
  obtain ⟨a,b,c,tri⟩ := exists_distTriang_derivedLowerShriek_openClosed_plus Λ j u v outside K
  let T := DerivedCategory.Plus.ι.mapTriangle.obj (Triangle.mk a b c)
  have tr : T ∈ distTriang _ := tri
  have step : i-1+1 = i := by omega
  exact ObjectProperty.prop_mid_of_exact₄ (ObjectProperty.prop_obj₂_of_exact (P))
    (DerivedCategory.HomologySequence.δ_comp T tr (i-1) i step)
    (by simp only [← Functor.map_comp,comp_distTriang_mor_zero₁₂ _ tr,Functor.map_zero])
    (DerivedCategory.HomologySequence.comp_δ T tr i (i+1) rfl)
    (DerivedCategory.HomologySequence.exact₁ T tr (i-1) i step)
    (DerivedCategory.HomologySequence.exact₂ T tr i)
    (DerivedCategory.HomologySequence.exact₃ T tr i (i+1) rfl) cl op cr on

omit [IsNoetherianRing Λ] in
/-- For a finite étale boundary, local constancy of the two required input
cohomology sheaves is enough. Their compact push has no higher correction. -/
theorem residualBoundary_finiteEtale [CompactSpace S] [QuasiSeparatedSpace S] [CompactSpace Z] [QuasiSeparatedSpace Z] [Finite Λ] (b : Z ⟶ S) [IsFinite b] [Etale b]
    (J : CompactificationOf (Over.mk b)) (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ Z)) (i : ℤ)
    (input : IsFiniteTypeLocallyConstant Λ Z.smallEtaleTopology
      ((DerivedCategory.Plus.homologyFunctor _ i).obj M)) :
    P ((H i).obj ((derivedLowerShriek.{0,0} b J Λ).obj M)) := by
  let F := etaleModuleDirectImage.{0,0} Λ b
  let c := (derivedLowerShriekCompactificationIsoUniv b J (CompactificationOf.ofProper b) Λ).app
    ⟨M,isTorsionPlus_of_finite Λ Z M⟩
  let e := (H i).mapIso (c ≪≫ (derivedLowerShriekOfProperIso Λ b).app M) ≪≫
    (Stacks.DerivedFunctor.exactRightDerivedPlusHomologyIso F i).app M
  exact isFiniteTypeLocallyConstant_congr _ Λ e.symm
    (isFiniteTypeLocallyConstant_finiteEtalePushforward_modules.{0,0,0} b Λ _ input)

end DimensionGrowth.Fourier
