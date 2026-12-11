/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFiniteEtaleRepresentatives
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksExtensionByZero
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.CategoryTheory.EssentialImage
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.DenseSubsite

/-! Descent of a diagram of finite locally constant arithmetic modules
from the Stacks coefficient universe to modules on the original site. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Deligne
open EtaleSiteComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) (R : Type) [CommRing R]
local instance smallCoefficientTowerLimits : HasLimitsOfSize.{0,0} (ModuleCat.{1} R) := hasLimitsOfSizeOfUnivLE _
local notation "J" => X.smallEtaleTopology
local notation "M" => ModuleCat.{1} R
local notation "L" => ModuleCat.uliftFunctor.{1,0} R
local notation "U" => sheafCompose (J) (forget (M))

/-- All sections of a finite locally constant module sheaf are small.
The finite étale representative of its underlying set sheaf is taken
on the same arithmetic scheme. -/
theorem finiteLocallyConstantModule_smallSections (F : Sheaf (J) (M))
    (hc : Stacks.ConstantSheaf.IsFiniteLocallyConstant (J) ((U).obj F)) (V : X.Etaleᵒᵖ) :
    Small.{0} (F.obj.obj V) := by
  let B := BigEtaleSite.containing X
  have h := BigEtaleSite.contains_containing X
  let G := SmallEtale.toEtaleSite B X h
  let H := (SmallEtale.sheafEquiv B X h (Type 1)).inverse
  obtain ⟨A, _, ⟨rep⟩⟩ := boundedRepresentative_of_finiteLocallyConstant X B h _ hc
  let T := G.obj A
  let Z : Sheaf (J) Type := ⟨_, etaleTestRepresentable_isSheaf X T⟩
  let Z' := (sheafCompose (J) uliftFunctor.{1,0}).obj Z
  let e : H.obj ((U).obj F) ≅ H.obj Z' :=
    rep ≪≫ ObjectProperty.isoMk _ (boundedRepresentableIso X B h A).symm
  let u := ((sheafToPresheaf (J) (Type 1)).mapIso (H.preimageIso e)).app V
  exact ⟨_, ⟨u.toEquiv.trans Equiv.ulift⟩⟩

/-- A sheaf of large modules with small sections is a lift of an actual
small module sheaf; descent of the sheaf axiom uses full faithfulness. -/
theorem moduleLift_essImage_of_small (F : Sheaf (J) (M)) (h : ∀ V, Small.{0} (F.obj.obj V)) :
    (sheafCompose (J) (L)).essImage F := by
  have ho (V : X.Etaleᵒᵖ) : (L).essImage (F.obj.obj V) := by
    have := h V
    refine ⟨ModuleCat.of R (Shrink.{0} (F.obj.obj V)), ⟨?_⟩⟩
    exact (ULift.moduleEquiv.trans (Shrink.linearEquiv R (F.obj.obj V))).toModuleIso
  let P := Functor.essImage.liftFunctor F.obj (L) ho
  let e : P ⋙ (L) ≅ F.obj := Functor.essImage.liftFunctorCompIso F.obj (L) ho
  have hp : Presheaf.IsSheaf (J) P := Presheaf.isSheaf_of_isSheaf_comp (J) P (L)
    ((Presheaf.isSheaf_of_iso_iff e).mpr F.property)
  exact ⟨⟨P, hp⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

/-- The whole finite locally constant diagram descends, with its given
transition maps, through change of module universe. -/
theorem finiteLocallyConstantModuleTower_descends {I : Type*} [Category* I]
    (D : I ⥤ Sheaf (J) (M))
    (hc : ∀ i, Stacks.ConstantSheaf.IsFiniteLocallyConstant (J) ((U).obj (D.obj i))) :
    ∃ E : I ⥤ Sheaf (J) (ModuleCat.{0} R), Nonempty (E ⋙ sheafCompose (J) (L) ≅ D) := by
  have h i := moduleLift_essImage_of_small X R (D.obj i)
    (finiteLocallyConstantModule_smallSections X R (D.obj i) (hc i))
  exact ⟨Functor.essImage.liftFunctor D _ h, ⟨Functor.essImage.liftFunctorCompIso D _ h⟩⟩

/-- A diagram given on Stacks' bounded site has a model on the original
small site in the original module universe. The comparison on the full
site preserves every morphism of the given diagram. -/
theorem boundedFiniteLocallyConstantModuleTower_descends
    (B : BigEtaleSite.{0}) (h : B.Contains X) {I : Type*} [Category* I]
    (D : I ⥤ Sheaf (SmallEtale.topology B X h) (M))
    (hc : ∀ i, Stacks.ConstantSheaf.IsFiniteLocallyConstant (SmallEtale.topology B X h)
      ((sheafCompose _ (forget (M))).obj (D.obj i))) :
    ∃ E : I ⥤ Sheaf (J) (ModuleCat.{0} R), Nonempty (E ⋙ sheafCompose (J) (L) ≅
      D ⋙ (SmallEtale.sheafEquiv B X h (M)).functor) := by
  let e := SmallEtale.sheafEquiv B X h (M)
  apply finiteLocallyConstantModuleTower_descends
  intro i
  apply (SmallEtale.isFiniteLocallyConstant_iff_toEtaleSite B X h _).mpr
  exact Stacks.ConstantSheaf.isFiniteLocallyConstant_congr _ ((sheafCompose _ (forget (M))).mapIso
    (e.unitIso.app (D.obj i))) (hF := hc i)

end DimensionGrowth.Deligne
