/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleInverseImage
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleGlobalSectionsUnit
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! The constant-sheaf comparison and restriction of module Ext classes on
small étale sites, extracted from SelfMapCohomologyExt and EtaleModuleExtForgetPullback. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
universe u r
namespace Stacks.EtaleCohomology

section Constant

variable (Λ : Type r) [Ring Λ] {Y S : Scheme.{u}} (f : Y ⟶ S)

/-- **Inverse image carries constant sheaves of modules to constant sheaves of modules**: both
`f^{-1} ∘ (constant sheaf on S)` and the constant sheaf on `Y` are left adjoint to evaluation at
the final object, since base change carries the final object to the final object. -/
public def etaleModuleInverseImageConstantIso :
    constantSheaf S.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ) ⋙
        etaleModuleInverseImage.{u, r} Λ f ≅
      constantSheaf Y.smallEtaleTopology (ModuleCat.{max (u + 1) r} Λ) := by
  let : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    (HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities :
        MorphismProperty.IsMultiplicative
          (@Etale : MorphismProperty Scheme.{u})).toContainsIdentities
  let T : S.Etale := MorphismProperty.Over.mk ⊤ (𝟙 S) (by infer_instance)
  let hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal _ _
  let hGT := hT.isTerminalObj (smallEtaleBaseChange f)
  exact ((constantSheafAdj _ _ hT).comp (etaleModuleInverseImageAdj.{u, r} Λ f)).leftAdjointUniq
    (constantSheafAdj _ _ hGT)

end Constant

section Restriction

local instance (X : Scheme.{u}) (Λ : Type) [Ring Λ] : HasExt.{u + 1} (EtaleModules.{u,0} Λ X) := by
  exact hasExt_of_enoughInjectives.{u + 1} _

variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{u}} (g : Y ⟶ X)
attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- **Restriction on `Ext` of sheaves of modules along `g : Y ⟶ X`**:
`Ext^i_Λ(Λ_X, M) →+ Ext^i_Λ(Λ_Y, g^{-1} M)`, apply the exact inverse image and precompose with
`Λ_Y ≅ g^{-1} Λ_X`. -/
def etaleModuleExtRestriction (M : EtaleModules.{u, 0} Λ X) (i : ℕ) :
    Ext.{u + 1} (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology)
        M i →+
      Ext.{u + 1} (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ Y.smallEtaleTopology)
        ((etaleModuleInverseImage.{u, 0} Λ g).obj M) i where
  toFun a := (Ext.mk₀ ((etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app
    (ModuleCat.of Λ (ULift.{u + 1} Λ)))).comp
      (a.mapExactFunctor (etaleModuleInverseImage.{u, 0} Λ g)) (zero_add i)
  map_zero' := by simp
  map_add' a b := by simp [Ext.mapExactFunctor_add]

/-- The value of `etaleModuleExtRestriction` on an `Ext` class `a` is
`(Λ_Y ≅ g^{-1} Λ_X) ∘ g^{-1} a`. -/
theorem etaleModuleExtRestriction_apply (M : EtaleModules.{u, 0} Λ X) {i : ℕ}
    (a : Ext.{u + 1} (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ
      X.smallEtaleTopology) M i) :
    etaleModuleExtRestriction Λ g M i a = (Ext.mk₀
      ((etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app
        (ModuleCat.of Λ (ULift.{u + 1} Λ)))).comp
      (a.mapExactFunctor (etaleModuleInverseImage.{u, 0} Λ g)) (zero_add i) :=
  rfl

end Restriction

end Stacks.EtaleCohomology
