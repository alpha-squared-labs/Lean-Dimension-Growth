/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckPullbackUnit
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleCompIso
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedLeftUnit

/-! The standard rank-one derived constant complex is pulled back from the
base equivariantly for the geometric action of every deck transformation. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.DerivedCategoryComparisons
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem inverseSquare {C : Type*} [Category* C] {A B M N : C}
    (e : A ≅ B) (f : M ≅ N) (s : A ⟶ M) (t : B ⟶ N) (h : e.hom ≫ t = s ≫ f.hom) :
    e.inv ≫ s = t ≫ f.inv := by
  apply (cancel_epi e.hom).mp
  rw [e.hom_inv_id_assoc,← Category.assoc,h,Category.assoc,f.hom_inv_id,Category.comp_id]

variable (Λ : Type) [CommRing Λ]
local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "η" F:arg => (Functor.mapDerivedCategorySingleFunctor F 0)
local notation "i" f:arg g:arg => etaleModuleInverseImageCompIso.{0,0} Λ f g
local notation "C" f:arg g:arg => etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ f g
local notation "c" f:arg => etaleModuleInverseImageConstantIso.{0,0} Λ f
local notation "k" f:arg => etaleDerivedInverseImageSingleConstantIso.{0,0} Λ f
local notation "A" S:arg => Stacks.Cohomology.GlobalSections.constantModuleSheaf.{0} Λ (Scheme.smallEtaleTopology S)
local notation "s" S:arg => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ S) 0
variable {X Y Z : Scheme.{0}}

theorem phaseInverseImage_namedComposite (f : X ⟶ Y) (g : Y ⟶ Z) :
    (etaleModuleInverseImageCompIso'.{0,0} Λ f g (f ≫ g) rfl).inv = (i f g).inv := by
  apply (conjugateEquiv (etaleModuleInverseImageAdj Λ (f ≫ g))
    ((etaleModuleInverseImageAdj Λ g).comp (etaleModuleInverseImageAdj Λ f))).injective
  rw [conjugateEquiv_etaleModuleInverseImageCompIso_inv_univ]
  exact Equiv.apply_symm_apply _ _

/-- Composition of exact pullbacks on a single object, with its specified abelian composition isomorphism. -/
private theorem exactSingle {C₁ C₂ C₃ : Type*}
    [Category* C₁] [Abelian C₁] [HasDerivedCategory C₁]
    [Category* C₂] [Abelian C₂] [HasDerivedCategory C₂]
    [Category* C₃] [Abelian C₃] [HasDerivedCategory C₃]
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₃) (H : C₁ ⥤ C₃)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (e : H ≅ F ⋙ G) (V : C₁) :
    ((mapDerivedCategoryIsoOfNatIso _ _ e ≪≫ Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso F G).inv.app
      ((DerivedCategory.singleFunctor C₁ 0).obj V)) ≫ (η H).hom.app V =
      G.mapDerivedCategory.map ((η F).hom.app V) ≫ (η G).hom.app (F.obj V) ≫
        (DerivedCategory.singleFunctor C₃ 0).map (e.inv.app V) := by
  let q := DerivedCategory.singleFunctor C₃ 0
  let t := (DerivedCategory.singleFunctor C₁ 0).obj V
  let e' := mapDerivedCategoryIsoOfNatIso _ _ e
  have square := Functor.mapDerivedCategorySingleFunctor_isoOfNatIso_app _ _ e 0 V
  have invSquare := inverseSquare (e'.app t) (q.mapIso (e.app V))
    ((η H).hom.app V) ((η (F ⋙ G)).hom.app V) square
  have h := Functor.mapDerivedCategorySingleFunctor_comp_app F G 0 V
  change ((Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso F G).inv.app t ≫ (e'.app t).inv) ≫ _ = _
  rw [Category.assoc,invSquare,← Category.assoc,h,Category.assoc]
  rfl

theorem phaseInversePair_single (f : X ⟶ Y) (g : Y ⟶ Z) (V : EtaleModules.{0,0} Λ Z) :
    (C f g).inv.app ((s Z).obj V) ≫ (η (P (f ≫ g))).hom.app V =
      (D f).map ((η (P g)).hom.app V) ≫ (η (P f)).hom.app ((P g).obj V) ≫ (s X).map ((i f g).inv.app V) :=
  exactSingle (P g) (P f) (P (f ≫ g)) (i f g) V

end DimensionGrowth.Fourier
