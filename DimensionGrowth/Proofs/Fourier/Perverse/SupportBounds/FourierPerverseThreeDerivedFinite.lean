/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseThreeDegreeOrthogonal
import StacksFrontier.Homology.DerivedIndexing.Basic
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlaneAmbientComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.RightDerivedPlus
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! The derived adjunction at a normal quasi-finite stratum, including strata in the boundary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard hasSheafify_over_etaleModules_locallyConstantSections
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)


variable {W : Scheme.{0}} [IsIntegral W] [IsNormal W] [IsNoetherian W]


/-- For a three-degree lisse complex, finiteness of the single
ordinary sheaf R¹j_*H⁻² suffices for both low cohomology sheaves of Rj_*. -/
theorem vectorStratum_threeDerivedConstructible (j : W ⟶ (V))
    [IsSeparated j] [LocallyQuasiFinite j] [LocallyOfFiniteType j] [QuasiCompact j]
    (N : DerivedCategory.Plus (EtaleModules.{0,0} Λ W)) (ge : N.IsGE (-2)) (le : N.IsLE 0)
    (ls : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.smallEtaleTopology
      ((DerivedCategory.Plus.homologyFunctor _ i).obj N))
    (hc₁ : IsConstructibleEtaleModule Λ (((etaleModuleDirectImage.{0,0} Λ j).rightDerived 1).obj
      ((DerivedCategory.Plus.homologyFunctor _ (-2)).obj N))) :
    ∀ i : ℤ, -2 ≤ i → i ≤ -1 → IsConstructibleEtaleModule Λ ((H i).obj
      ((etaleModuleDirectImage.{0,0} Λ j).rightDerivedFunctorPlus.obj N)) := by
  let A := EtaleModules.{0,0} Λ W
  let F := etaleModuleDirectImage.{0,0} Λ j
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  let D := (t.triangleLTGE (-1)).obj N
  have d := t.triangleLTGE_distinguished (-1) N
  let E := F.rightDerivedFunctorPlus.mapTriangle.obj D
  have d' := F.rightDerivedFunctorPlus.map_distinguished D d
  have geR : D.obj₃.IsGE (-1) := inferInstanceAs (t.IsGE ((t.truncGE (-1)).obj N) (-1))
  have leR : D.obj₃.IsLE 0 := inferInstanceAs (t.IsLE ((t.truncGE (-1)).obj N) 0)
  have : D.obj₁.IsGE (-2) := inferInstanceAs (t.IsGE ((t.truncLT (-1)).obj N) (-2))
  have : D.obj₁.IsLE (-2) := t.isLE_truncLT_obj N (-1) (-2) (by decide)
  obtain ⟨M,⟨iso⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE D.obj₁ (-2)
  let Hsrc := DerivedCategory.Plus.homologyFunctor A (-2)
  have lo := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app (-1) (-2) (by decide) N
  let h := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := A) (-2)).app M
  let bottomIso := h.symm ≪≫ Hsrc.mapIso iso.symm ≪≫ asIso (Hsrc.map ((t.truncLTι (-1)).app N))
  let θ := F.rightDerivedFunctorPlus.mapIso (iso ≪≫ (DerivedCategory.Plus.singleFunctor A (-2)).mapIso bottomIso)
  let M₀ := Hsrc.obj N
  let e (q : ℕ) (i : ℤ) (eq : (q : ℤ) + (-2) = i) :=
    ((H i).mapIso θ) ≪≫ (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
      F.rightDerivedFunctorPlus q (-2) i eq).app M₀
  let C := IsConstructibleEtaleModule (X := (V)) Λ
  have : C.IsSerreClass := constructibleSerre Λ (V)
  have eR : E.obj₃.IsGE (-1) := F.isGE_rightDerivedFunctorPlus_obj D.obj₃ (-1)
  intro i lo hi
  interval_cases i
  · have u := DerivedCategory.Plus.isIso_homologyMap_mor₁_of_isGE₃ E d' (-2) (-1) eR (by decide)
    have hf := vectorStratum_lisseDirectImage_constructible k m Λ j M₀ (ls _ (by decide) (by decide))
    exact C.prop_of_iso ((asIso ((H (-2:ℤ)).map E.mor₁)).symm ≪≫ e 0 (-2) (by decide) ≪≫
      (Stacks.RightDerivedPlus.rightDerivedPlusZeroIso F).app M₀).symm hf
  · apply C.prop_X₂_of_exact ((H (-1:ℤ)).map_distinguished_exact E d')
    · exact C.prop_of_iso ((e 1 (-1) (by decide)) ≪≫
        ((Stacks.DerivedIndexing.rightDerivedIso F 1).app M₀).symm).symm hc₁
    · obtain ⟨bottom⟩ := stratumDerivedBottom_iso k m Λ j D.obj₃ geR leR
      have u := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app (-1) (-1) le_rfl N
      let η := asIso ((DerivedCategory.Plus.homologyFunctor A (-1)).map ((t.truncGEπ (-1)).app N))
      exact C.prop_of_iso (bottom ≪≫ F.mapIso η.symm).symm
        (vectorStratum_lisseDirectImage_constructible k m Λ j _ (ls _ (by decide) (by decide)))
end DimensionGrowth.Fourier
