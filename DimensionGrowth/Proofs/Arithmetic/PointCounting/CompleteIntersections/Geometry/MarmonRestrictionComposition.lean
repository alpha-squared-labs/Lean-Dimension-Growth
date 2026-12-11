/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CupProductRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.UnitSheafEndomorphism
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules

/-! Functoriality of restriction on the finite constant Yoneda groups used for Frobenius. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.ExtTransport
namespace DimensionGrowth.Marmon

attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "unitOn" N:arg X:arg => constantModuleSheaf (ZMod N) (Scheme.smallEtaleTopology X)

private theorem constantRestriction_transport {X Y : Scheme.{0}} (N : ℕ) (a : Y ⟶ X) (i : ℕ)
    (x : Ext (unitOn N X) (unitOn N X) i) :
    constantExtRestriction (ZMod N) a i x =
      transport (etaleModuleInverseImage.{0,0} (ZMod N) a) (constantInverseImageIso (ZMod N) a).hom
        (constantInverseImageIso (ZMod N) a).inv i x := by
  rw [constantExtRestriction_apply, transport_apply, sandwich_apply, Ext.comp_assoc_of_third_deg_zero]

/-- On a preconnected source the two identifications of the pulled-back
constant line differ by a scalar, whose conjugation fixes every Ext class. -/
theorem finiteConstantRestriction_composite {X Y Z : Scheme.{0}} [PreconnectedSpace Z]
    (N : ℕ) [NeZero N] (a : Y ⟶ X) (b : Z ⟶ Y) (i : ℕ)
    (x : Ext (unitOn N X) (unitOn N X) i) :
    constantExtRestriction (ZMod N) b i (constantExtRestriction (ZMod N) a i x) =
      constantExtRestriction (ZMod N) (b ≫ a) i x := by
  let R := ZMod N
  let G := etaleModuleInverseImage.{0,0} R b
  let H := etaleModuleInverseImage.{0,0} R (b ≫ a)
  let θ := etaleModuleInverseImageCompIso.{0,0} R b a
  let e := constantInverseImageIso R b ≪≫ G.mapIso (constantInverseImageIso R a) ≪≫
    (θ.app (unitOn N X)).symm
  let c := constantInverseImageIso R (b ≫ a)
  have : EnoughInjectives (EtaleModules.{0,0} R X) := etaleModules_enoughInjectives R X
  simp only [constantRestriction_transport]
  rw [transport_transport _ _ _ θ]
  change transport H e.hom e.inv i x = transport H c.hom c.inv i x
  let u := e ≪≫ c.symm
  have eq := KummerFlag.sandwich_eq_self_of_comp_eq_id (X := Z) (N := N) u.hom_inv_id
    (transport H c.hom c.inv i x)
  rw [sandwich_transport] at eq
  simpa [u, Category.assoc] using eq

/-- An arithmetic square which commutes on schemes commutes on the
actual finite constant groups in every degree. -/
theorem finiteConstantRestriction_naturality {X Y : Scheme.{0}} [PreconnectedSpace Y]
    (N : ℕ) [NeZero N] (a : Y ⟶ X) (f : X ⟶ X) (g : Y ⟶ Y) (square : g ≫ a = a ≫ f)
    (i : ℕ) (x : Ext (unitOn N X) (unitOn N X) i) :
    constantExtRestriction (ZMod N) g i (constantExtRestriction (ZMod N) a i x) =
      constantExtRestriction (ZMod N) a i (constantExtRestriction (ZMod N) f i x) := by
  rw [finiteConstantRestriction_composite, finiteConstantRestriction_composite, square]

end DimensionGrowth.Marmon
