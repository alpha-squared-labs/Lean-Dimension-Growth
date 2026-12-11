/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportFunctoriality.BoundedBelowBaseChangeToDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenImmersionBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperFrobeniusLeray

/-! Detecting the canonical forget-supports comparison in isomorphic coordinates. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]
local notation "P" g:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ g

/-- Inverse image along an isomorphism of schemes detects isomorphisms on D⁺. -/
theorem coordinatePullback_reflectsIso {Y Y' : Scheme.{0}} (b : Y' ≅ Y)
    {M N : DerivedCategory.Plus (EtaleModules.{0,0} Λ Y)} (m : M ⟶ N) (h : IsIso ((P b.hom).map m)) : IsIso m := by
  let c : (P b.hom) ⋙ (P b.inv) ≅ 𝟭 _ := (etaleModuleDerivedInverseImagePlusCompIsoAny Λ b.inv b.hom).symm ≪≫
    eqToIso (by rw [b.inv_hom_id]) ≪≫ etaleModuleDerivedInverseImagePlusIdIso Λ Y
  exact (NatIso.isIso_map_iff c m).mp (inferInstanceAs (IsIso ((P b.inv).map ((P b.hom).map m))))

variable [Finite Λ] {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'} (b : Y' ≅ Y) (a : X' ⟶ X)
    (sq : IsPullback a f' f b.hom) (j : CompactificationOf (Over.mk f))
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ X))

/-- The canonical map for f is invertible if it is so in an isomorphic
frequency coordinate, with the induced source and compactification. -/
theorem compactToStar_of_coordinateIso (h : IsIso ((derivedLowerShriekToDirectImage.{0,0} Λ f' (j.baseChange sq)).app
    ((P a).obj K))) : IsIso ((derivedLowerShriekToDirectImage.{0,0} Λ f j).app K) := by
  let K' : (isTorsionPlus.{0,0} Λ X).FullSubcategory := ⟨K,isTorsionPlus_of_finite Λ _ K⟩
  let m := (derivedLowerShriekToDirectImage.{0,0} Λ f j).app K
  let bc := (etaleModuleDerivedBaseChange.{0,0} Λ f f' b.hom a sq.w.symm).app K
  have : IsIso bc := isIso_etaleModuleDerivedBaseChange_of_isOpenImmersion Λ f sq K
  have w := derivedLowerShriekBaseChangeIso_hom_comp_toDirectImage Λ sq j K'
  have : IsIso ((P b.hom).map m ≫ bc) := by
    rw [show (P b.hom).map m ≫ bc = _ from w.symm]
    exact inferInstanceAs (IsIso ((derivedLowerShriekBaseChangeIso Λ sq j).hom.app K' ≫
      (derivedLowerShriekToDirectImage.{0,0} Λ f' (j.baseChange sq)).app ((P a).obj K)))
  exact coordinatePullback_reflectsIso Λ b m (IsIso.of_isIso_comp_right ((P b.hom).map m) bc)

end DimensionGrowth.Fourier
