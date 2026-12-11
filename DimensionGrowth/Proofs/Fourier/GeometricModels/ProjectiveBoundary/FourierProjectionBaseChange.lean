/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseFiniteProjection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.InverseImageBaseChangeSquare

/-! Compatibility of the projection formula used by the Fourier kernel with
the base change square of a covering transformation, using the same derived
tensor and the same adjunction as the finite projection isomorphism. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped CategoryTheory.Prod
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  Stacks.EtaleCohomology.instHasSheafifyCRingedToposEtaleRingedSiteJType
attribute [local instance] etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
  AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
variable (Λ : Type) [CommRing Λ] {X Y X' Y' : Scheme.{0}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "pb" f₀:arg => etaleModuleDerivedInverseImage.{0,0} Λ f₀
local notation "pf" f₀:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f₀
local notation "adj" f₀:arg => etaleModuleDerivedInverseImageAdj.{0,0} Λ f₀
local notation "T" S:arg => Functor.uncurry.obj (etaleDerivedTensor.{0,0} Λ S)
local notation "α" f₀:arg => etaleDerivedInverseImageTensorIso.{0,0} Λ f₀
local notation "sq" => etaleModuleDerivedInverseImageSquareIso Λ f g f' g' w
local notation "bc" => etaleModuleDerivedSquareBaseChange Λ f g f' g' w
local notation "proj" f₀:arg => etalePushforwardProjectionMap.{0,0} Λ f₀

/-- The Fourier tensor comparisons commute with the inverse-image square
on any pair of inputs, including two objects pulled back from the base. -/
theorem phaseTensorPullback_square (M N : DerivedCategory (sh Y)) :
    Stacks.AffineProjectionFormula.TensorComparisonCompatible (sq) (Iso.refl _)
      (T Y) (T Y') (T X) (T X') (α f).hom (α f').hom (α g).hom (α g').hom M N := by
  let s := etaleRingedToposHomSquareTwoIso.{0,0} Λ f g f' g' w
  exact Stacks.CategoryTheory.ProjectionMapTransport.tensorComparisonCompatible_transportSquareIso
    (etaleDerivedEquivalence.{0,0} Λ Y) (etaleDerivedEquivalence.{0,0} Λ X)
    (etaleDerivedEquivalence.{0,0} Λ Y') (etaleDerivedEquivalence.{0,0} Λ X')
    (etaleRingedDerivedPullbackIso.{0,0} Λ f) (etaleRingedDerivedPullbackIso.{0,0} Λ f')
    (etaleRingedDerivedPullbackIso.{0,0} Λ g) (etaleRingedDerivedPullbackIso.{0,0} Λ g')
    (Stacks.Sheaves.DerivedPullback.OfToposHom.derivedPullbackTensorIso (etaleRingedToposHom.{0,0} Λ f))
    (Stacks.Sheaves.DerivedPullback.OfToposHom.derivedPullbackTensorIso (etaleRingedToposHom.{0,0} Λ f'))
    (Stacks.Sheaves.DerivedPullback.OfToposHom.derivedPullbackTensorIso (etaleRingedToposHom.{0,0} Λ g))
    (Stacks.Sheaves.DerivedPullback.OfToposHom.derivedPullbackTensorIso (etaleRingedToposHom.{0,0} Λ g'))
    (RingedToposHom.TwoIso.derivedPullbackSquareIso.{1} s) (Iso.refl _) M N
    (RingedToposHom.TwoIso.tensorComparisonCompatible.{1} s _ _)

/-- The base-change hexagon for the actual derived tensor and proper
projection map used to define the finite phase splitting. -/
theorem phaseProjection_baseChange (E : DerivedCategory (EtaleModules.{0,0} Λ X)) (K : DerivedCategory (EtaleModules.{0,0} Λ Y)) :
    (α g).hom.app ((pf f).obj E,K) ≫
      (T Y').map ((bc) E ×ₘ 𝟙 ((pb g).obj K)) ≫ (proj f') ((pb g').obj E) ((pb g).obj K) =
    (pb g).map ((proj f) E K) ≫ (bc) ((T X).obj (E,(pb f).obj K)) ≫
      (pf f').map ((α g').hom.app (E,(pb f).obj K) ≫ (T X').map (𝟙 _ ×ₘ (sq).inv.app K)) := by
  have h := phaseTensorPullback_square Λ f g f' g' w ((pf f).obj E) K
  have hex := Stacks.AffineProjectionFormula.adjunctionTensorMap_baseChange_square
    (adj f) (adj f') (sq) (Iso.refl _) (T Y) (T Y') (T X) (T X')
    (α f).hom (α f').hom (α g).hom (α g').hom E K h
  simp only [Stacks.AffineProjectionFormula.squareCompositeIso_inv_app,Iso.refl_hom,NatTrans.id_app,Category.id_comp] at hex
  exact hex

/-- The projection formula also intertwines maps descending both pulled-back
factors. In a deck square these are the coefficient and base descent maps. -/
theorem phaseProjection_baseChange_descent (E : DerivedCategory (sh X)) (K : DerivedCategory (sh Y))
    {E' : DerivedCategory (sh X')} {K' : DerivedCategory (sh Y')}
    (u : (pb g').obj E ⟶ E') (v : (pb g).obj K ⟶ K') :
    (α g).hom.app ((pf f).obj E,K) ≫
      (T Y').map (((bc) E ≫ (pf f').map u) ×ₘ v) ≫ (proj f') E' K' =
    (pb g).map ((proj f) E K) ≫ (bc) ((T X).obj (E,(pb f).obj K)) ≫
      (pf f').map ((α g').hom.app (E,(pb f).obj K) ≫
        (T X').map (u ×ₘ ((sq).inv.app K ≫ (pb f').map v))) := by
  have first : ((bc) E ≫ (pf f').map u) ×ₘ v =
      ((bc) E ×ₘ 𝟙 _) ≫ ((pf f').map u ×ₘ v) := by
    ext <;> simp
  have last : (𝟙 _ ×ₘ (sq).inv.app K) ≫ (u ×ₘ (pb f').map v) =
      u ×ₘ ((sq).inv.app K ≫ (pb f').map v) := by
    ext <;> simp
  have nat := CategoryTheory.adjunctionTensorMap_natural (adj f') (T Y') (T X') (α f').hom u v
  change (T Y').map ((pf f').map u ×ₘ v) ≫ (proj f') E' K' =
    (proj f') ((pb g').obj E) ((pb g).obj K) ≫ (pf f').map ((T X').map (u ×ₘ (pb f').map v)) at nat
  rw [first,(T Y').map_comp,Category.assoc,nat,← Category.assoc ((T Y').map _),← Category.assoc,
    phaseProjection_baseChange Λ f g f' g' w E K]
  simp only [Category.assoc,← (pf f').map_comp,← (T X').map_comp,last]

end DimensionGrowth.Fourier
