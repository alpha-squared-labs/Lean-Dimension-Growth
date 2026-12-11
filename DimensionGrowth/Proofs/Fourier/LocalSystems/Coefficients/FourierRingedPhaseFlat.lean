/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierEtaleTensorComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatCoproduct

/-! An exact tensor on étale module sheaves is flat in the ringed-site
presentation, and the two abelian functors are canonically identified. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Stacks.EtaleCohomology
open scoped CategoryTheory.Prod MonoidalCategory
namespace DimensionGrowth.Fourier
attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory isMonoidal_W_etaleModules
  RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] (X : Scheme.{0}) (N : EtaleModules.{0,0} Λ X)
local notation "O₀" => (etaleRingedSite.{0,0} Λ X).O
local notation "E" => etaleModulesEquivalence.{0,0} Λ X
local notation "T" => Stacks.SheafOfModules.Tensor.sheafTensor (O₀)
local notation "r" => (E).functor.obj N

private def tensorRightComparison :
    (E).functor ⋙ (T).flip.obj (r) ≅ tensorRight N ⋙ (E).functor :=
  NatIso.ofComponents (fun M => (etaleModules_tensorPairIso Λ X).app (M,N)) (fun {M M'} f => by
    have w := (etaleModules_tensorPairIso Λ X).hom.naturality (f ×ₘ 𝟙 N)
    change (((T).map ((E).functor.map f)).app (r) ≫ ((T).obj _).map ((E).functor.map (𝟙 N))) ≫ _ = _ ≫ (E).functor.map (f ⊗ₘ 𝟙 N) at w
    rw [(E).functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, tensorHom_id] at w
    exact w)

/-- On the ringed étale site the image of a sheaf with exact tensor is flat. -/
theorem etaleModules_flatOfExact (exactN : IsExactTensorRight Λ N) :
    AlgebraicGeometry.SheafOfModules.IsFlat (O := (O₀)) (r) := by
  have := exactN.1
  have := exactN.2.1
  have := exactN.2.2
  let c : (E).inverse ⋙ tensorRight N ⋙ (E).functor ≅ (T).flip.obj (r) :=
    Functor.isoWhiskerLeft (E).inverse (tensorRightComparison Λ X N).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (E).counitIso ((T).flip.obj (r)) ≪≫ Functor.leftUnitor _
  exact (Stacks.SheafOfModules.FlatCoproduct.isFlat_iff_exactFunctor_sheafTensor (O₀) (r)).2
    ⟨preservesFiniteLimits_of_natIso c,preservesFiniteColimits_of_natIso c⟩

/-- Tensor by the image sheaf on the left corresponds to the right tensor
used in the definition of the Fourier integral. -/
def etaleModules_tensorLeftComparison :
    (E).functor ⋙ (T).obj (r) ≅ tensorRight N ⋙ (E).functor := by
  let c : (E).functor ⋙ (T).obj (r) ≅ tensorLeft N ⋙ (E).functor :=
    NatIso.ofComponents (fun M => (etaleModules_tensorPairIso Λ X).app (N,M)) (fun {M M'} f => by
      have w := (etaleModules_tensorPairIso Λ X).hom.naturality (𝟙 N ×ₘ f)
      change (((T).map ((E).functor.map (𝟙 N))).app _ ≫ ((T).obj _).map ((E).functor.map f)) ≫ _ = _ ≫ (E).functor.map (𝟙 N ⊗ₘ f) at w
      rw [(E).functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, id_tensorHom] at w
      exact w)
  exact c ≪≫ Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight N) (E).functor

end DimensionGrowth.Fourier
