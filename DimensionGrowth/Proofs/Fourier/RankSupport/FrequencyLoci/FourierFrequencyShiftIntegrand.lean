/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftBoundary
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShiftTwist

/-! Transport the original phase tensor, including its pulled-back input,
along a morphism of affine charts. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped CategoryTheory.Prod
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

variable (Λ : Type) [CommRing Λ]
local notation "P" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "T" S:arg => etaleDerivedTensor.{0,0} Λ S
local notation "s" S:arg => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ S) 0

/-- A specified phase pullback and the geometric input projection identify
the pullback of the full unbounded phase tensor with the new integrand. -/
def frequencyPhasePullbackTensor {X Y U : Scheme.{0}} (v : X ⟶ Y) (h : Y ⟶ U) (h' : X ⟶ U)
    (c : v ≫ h = h') {N : EtaleModules.{0,0} Λ Y} {M : EtaleModules.{0,0} Λ X}
    (e : (etaleModuleInverseImage.{0,0} Λ v).obj N ≅ M) (K : DerivedCategory (EtaleModules.{0,0} Λ U)) :
    (P v).obj (((T Y).obj ((s Y).obj N)).obj ((P h).obj K)) ≅
      ((T X).obj ((s X).obj M)).obj ((P h').obj K) := by
  subst h'
  let n := ((etaleModuleInverseImage.{0,0} Λ v).mapDerivedCategorySingleFunctor 0).app N ≪≫ (s X).mapIso e
  let t := (etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ v h).symm.app K
  exact (etaleDerivedInverseImageTensorIso.{0,0} Λ v).app (_,_) ≪≫
    (Functor.uncurry.obj (T X)).mapIso (n.prod t)

open Stacks.ArtinSchreier
variable {k B C : Type} [Field k] [Fintype k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    [ConnectedSpace (Spec (.of B))] [ConnectedSpace (Spec (.of C))] [Finite Λ] (ψ : AddChar k Λ)
    (site : BigEtaleSite.{0}) (sb : schemeSizeBelow site.cutoff (Spec (.of B)))
    (sc : schemeSizeBelow site.cutoff (Spec (.of C)))
    (zb : GeometricPoint (Spec (.of B))) (zc : GeometricPoint (Spec (.of C)))
local notation "L₀" g:arg q:arg => artinSchreierLevelSheaf k B g Λ ψ site sb zb q
local notation "L₁" g:arg q:arg => artinSchreierLevelSheaf k C g Λ ψ site sc zc q

/-- The affine phase and its base change can be specified by equal functions,
at independent geometric base points and with any choices of lifts. -/
theorem frequencyPhasePullback (φ : B →ₐ[k] C) (g : B) (g' : C) (hg : φ g = g')
    (q : (finiteEtaleFiberFunctor zb).obj (cover k B g)) (q' : (finiteEtaleFiberFunctor zc).obj (cover k C g')) :
    Nonempty ((etaleModuleInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom φ.toRingHom))).obj (L₀ g q) ≅ L₁ g' q') := by
  subst g'
  exact nonempty_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_of_basePoint B Λ ψ site sb φ sc q zc q'
end DimensionGrowth.Fourier
