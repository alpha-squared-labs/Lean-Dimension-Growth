/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierTensorGeometricBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckPullbackComposition
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.ProjectionFormulaProper
public import StacksFrontier.CategoryTheory.Sites.Cocontinuous.PushforwardSquareMate

/-! Recover the square of derived inverse images from the common geometric
mate and the two adjunctions used in the Fourier projection. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.CategoryTheory.BaseChange
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
  RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
variable (Λ : Type) [CommRing Λ]
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "P" m:arg => etaleModuleDerivedInverseImage.{0,0} Λ m
local notation "A" f:arg => etaleModuleDerivedInverseImageAdj.{0,0} Λ f
local notation "A₀" f:arg => etaleModuleDerivedAdjunction.{0,0} Λ f
local notation "m" f:arg g:arg t:arg w:arg => (Functor.mapDerivedCategoryCompIsoOfIso
  (etaleModuleInverseImageCompIso'.{0,0} Λ f g t w).symm).symm

/-- Identify the left adjoints of étale pullback with the common derived
direct image as right adjoint. This comparison depends only on the map of schemes. -/
def phasePullbackAdjunctionIso {X Y : Scheme.{0}} (f : X ⟶ Y) : P f ≅ P f :=
  (A f).leftAdjointUniq (A₀ f)

section Square
variable {X X' Y Y' : Scheme.{0}} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (t : X' ⟶ Y) (w₁ : t = g' ≫ f) (w₂ : t = f' ≫ g)
local notation "w" => w₁.symm.trans w₂
local notation "σ" => etaleModuleDerivedInverseImageSquareIso Λ f g f' g' (w)
local notation "σ₀" => (m f' g t w₂) ≪≫ (m g' f t w₁).symm
local notation "γ" a:arg => phasePullbackAdjunctionIso Λ a

/-- The two pullback squares differ by the uniquely specified comparisons
of the vertical adjunctions. -/
theorem phasePullbackSquare_coordinates (K : DerivedCategory (sh Y)) :
    (σ).hom.app K = (γ f').hom.app ((P g).obj K) ≫
      (σ₀).hom.app K ≫ (P g').map ((γ f).inv.app K) := by
  let β := etaleModuleDerivedBaseChangeGeneral.{0,0} Λ f g g' f' (w)
  have h₁ : mateEquiv (A f) (A f') (σ).hom = β := by
    apply NatTrans.ext
    funext M
    exact (show (mateEquiv (A f) (A f') (σ).hom).app M =
      etaleModuleDerivedSquareBaseChange Λ f g f' g' (w) M from by
        simp only [etaleModuleDerivedSquareBaseChange,Stacks.CategoryTheory.BaseChange.map,twoSquare,Stacks.CategoryTheory.BaseChange.pullbackComparison,TwoSquare.mk,
          Iso.refl_inv,Category.comp_id]) |>.trans (phaseTensor_baseChange_eq Λ f g f' g' (w) M)
  have h₂ : mateEquiv (A₀ f) (A₀ f') (σ₀).hom = β := by
    apply NatTrans.ext
    funext M
    exact etaleModuleDerivedBaseChangeMate_eq Λ f g g' f' t w₁ w₂ M
  have move := mateEquiv_symm_natTrans_app_leftAdjointUniq (A f) (A₀ f) (A f') (A₀ f') β K
  rw [← h₁,Equiv.symm_apply_apply] at move
  rw [h₁,← h₂,Equiv.symm_apply_apply] at move
  exact move

end Square
end DimensionGrowth.Fourier
