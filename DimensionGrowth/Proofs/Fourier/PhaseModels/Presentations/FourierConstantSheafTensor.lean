/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantPresheafTensor
public import Mathlib.CategoryTheory.Sites.Monoidal

/-! The ordinary tensor over the constant ring sheaf is the sheaf tensor of
modules over the coefficient ring. The comparison is natural in both inputs. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory CategoryTheory.Prod
namespace DimensionGrowth.Fourier
universe u
attribute [local instance] Sheaf.monoidalCategory
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type u} [SmallCategory C] (R : Type u) [CommRing R] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  [HasWeakSheafify J (ModuleCat.{u} R)]
  (O : Sheaf J CommRingCat.{u}) (a : (Functor.const Cᵒᵖ).obj (CommRingCat.of R) ⟶ O.obj)
  [Presheaf.IsLocallyInjective J (Sheaf.toRingCatMap J a)] [Presheaf.IsLocallySurjective J (Sheaf.toRingCatMap J a)]
local notation "M" => Stacks.PresheafOfModules.ofFunctor (C := C) R
local notation "S" => PresheafOfModules.moduleSheafification J a
local notation "E" => (@Stacks.ConstantRingModules.moduleSheafEquivalence C _ R (inferInstance : Ring R) J (Sheaf.toRingCat J O) (Sheaf.toRingCatMap J a)).inverse
local notation "T" => Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor O)
local notation "D" => presheafToSheaf J (ModuleCat R)
local notation "U" => sheafToPresheaf J (ModuleCat R)

/-- The two ways to sheafify a module-valued presheaf are the left adjoints
of the same underlying-presheaf functor. -/
def constantRing_tensorSheafification :
    (M) ⋙ (S) ≅ (D) ⋙ (E) := by
  let adj := (Stacks.ConstantRingModules.presheafEquivalence (C := C) R).symm.toAdjunction.comp
    (PresheafOfModules.sheafificationAdjunction (Sheaf.toRingCatMap J a))
  let adj' := (sheafificationAdjunction J (ModuleCat R)).comp
    (@Stacks.ConstantRingModules.moduleSheafEquivalence C _ R (inferInstance : Ring R) J (Sheaf.toRingCat J O) (Sheaf.toRingCatMap J a)).symm.toAdjunction
  exact adj.leftAdjointUniq (adj'.ofNatIsoRight (@Stacks.ConstantRingModules.toModuleSheafCompSheafToPresheafIso C _ R (inferInstance : Ring R) J (Sheaf.toRingCat J O) (Sheaf.toRingCatMap J a)))

/-- Tensor comparison before passing from presheaf presentations to arbitrary sheaves. -/
def constantRing_tensorOnPresentations :
    ((D) ⋙ (E)).prod ((D) ⋙ (E)) ⋙ (T) ≅ tensor _ ⋙ (D) ⋙ (E) := by
  let s := constantRing_tensorSheafification R J O a
  let p : tensor (Cᵒᵖ ⥤ ModuleCat R) ⋙ (M) ≅ (M).prod (M) ⋙ Functor.uncurry.obj
      (PresheafOfModules.tensorBifunctor ((Functor.const Cᵒᵖ).obj (CommRingCat.of R))) :=
    NatIso.ofComponents (fun X => constantPresheaf_tensorIso R X.1 X.2)
      (fun {_ _} f => constantPresheaf_tensorIso_natural R f.1 f.2)
  exact Functor.isoWhiskerRight (NatIso.prod s.symm s.symm) (T) ≪≫
    Functor.isoWhiskerLeft ((M).prod (M)) (PresheafOfModules.sheafificationTensorIso J a) ≪≫
    Functor.isoWhiskerRight p.symm (S) ≪≫ Functor.isoWhiskerLeft (tensor _) s

end DimensionGrowth.Fourier
