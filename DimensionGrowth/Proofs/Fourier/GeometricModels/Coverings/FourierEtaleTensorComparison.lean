/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRingedTensorPresentation
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierTensorSmallModel

/-! The abelian equivalence used by the ringed-site Fourier tensor
preserves the original sheaf tensor, naturally in both variables. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Stacks.EtaleCohomology
open scoped CategoryTheory.Prod MonoidalCategory
namespace DimensionGrowth.Fourier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
attribute [local instance] RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] (X : Scheme.{0})
local notation "J" => etaleSmallModelTopology.{0,0} X
local notation "O" => (etaleRingedSite.{0,0} Λ X).O
local notation "A" => (tensorPresheafModel Λ X).functor
local notation "S" => presheafToSheaf (J) (ModuleCat.{1} (ULift.{1} Λ))
local notation "E" => (etaleRingedModulesEquivalence.{0,0} Λ X).functor
local notation "K" => (etaleModulesEquivalence.{0,0} Λ X).functor
local notation "D" => presheafToSheaf X.smallEtaleTopology (ModuleCat.{1} Λ)
local notation "U" => sheafToPresheaf X.smallEtaleTopology (ModuleCat.{1} Λ)
local notation "T" => Functor.uncurry.obj (Stacks.SheafOfModules.Tensor.sheafTensor (O))

private def onPresentations :
    ((D) ⋙ (K)).prod ((D) ⋙ (K)) ⋙ (T) ≅ (D).prod (D) ⋙ tensor _ ⋙ (K) := by
  let f : (D) ⋙ (K) ≅ (A) ⋙ (S) ⋙ (E) :=
    Functor.isoWhiskerRight (tensorPresheafModel_sheafification Λ X).symm (E)
  let m : (D).prod (D) ⋙ tensor _ ≅ tensor _ ⋙ (D) :=
    NatIso.ofComponents (fun V => Functor.Monoidal.μIso (D) V.1 V.2)
      (fun {_ _} v => Functor.LaxMonoidal.μ_natural (D) v.1 v.2)
  exact Functor.isoWhiskerRight (NatIso.prod f f) (T) ≪≫
    Functor.isoWhiskerLeft ((A).prod (A)) (ringed_tensorOnPresentations Λ X) ≪≫
    Functor.isoWhiskerRight (tensorPresheafModel_pair Λ X) ((S) ⋙ (E)) ≪≫
    Functor.isoWhiskerLeft (tensor _) f.symm ≪≫ Functor.isoWhiskerRight m.symm (K)

/-- Ordinary tensor over the ringed étale site equals the sheaf tensor over
the coefficient ring, on the original site and before passing to complexes. -/
def etaleModules_tensorPairIso :
    (K).prod (K) ⋙ (T) ≅ tensor (EtaleModules.{0,0} Λ X) ⋙ (K) := by
  let c := sheafificationNatIso X.smallEtaleTopology (ModuleCat.{1} Λ)
  let d := Functor.isoWhiskerRight c (K)
  exact Functor.isoWhiskerRight (NatIso.prod d d) (T) ≪≫
    Functor.isoWhiskerLeft ((U).prod (U)) (onPresentations Λ X) ≪≫
    Functor.isoWhiskerRight (NatIso.prod c.symm c.symm) (tensor _ ⋙ (K))

end DimensionGrowth.Fourier
