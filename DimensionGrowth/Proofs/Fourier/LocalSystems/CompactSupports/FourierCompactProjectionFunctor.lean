/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionProjectionFormula
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ProjectionFormula
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BraidingNatIso
import StacksFrontier.CategoryTheory.Adjunction.ProjectionFormulaMapCurried

/-! The compact projection formula for a fixed integrand as an isomorphism
of functors of the parameter complex. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] RingedSite.hasSheafCompose_forget₂_ringCat
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable (Λ : Type) [CommRing Λ]
local notation "D" X => DerivedCategory (EtaleModules.{0,0} Λ X)
local notation "T" X => etaleDerivedTensor.{0,0} Λ X
local notation "I" q => etaleModuleDerivedInverseImage.{0,0} Λ q
local notation "R" q => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ q

private def tensorSwap (X : Scheme.{0}) (E : D X) : (T X).obj E ≅ (T X).flip.obj E :=
by
  let e := etaleDerivedEquivalence.{0,0} Λ X
  let b := (Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.braidingNatIso (etaleRingedSite.{0,0} Λ X)
    (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct (etaleRingedSite.{0,0} Λ X).O)).app (e.functor.obj E)
  exact Functor.isoWhiskerLeft e.functor (Functor.isoWhiskerRight b e.inverse)

private def properTensorProjection [Finite Λ] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] (E : D X) :
    (T Y).obj ((R f).obj E) ≅ (I f) ⋙ (T X).obj E ⋙ (R f) := by
  have h (K : D Y) := isIso_etalePushforwardProjectionMap_of_isProper Λ isAddTorsion_of_finite f E K
  refine NatIso.ofComponents (fun K ↦ asIso (etalePushforwardProjectionMap.{0,0} Λ f E K)) ?_
  intro K K' g
  exact adjunctionTensorMap_natural_right_curried (etaleModuleDerivedInverseImageAdj.{0,0} Λ f)
    (T Y) (T X) (etaleDerivedInverseImageTensorIso.{0,0} Λ f).hom E g

/-- For any compactification, the torsion projection isomorphism is natural
in an arbitrary unbounded complex on its base. -/
def compactProjectionFunctor [Finite Λ] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (j : CompactificationOf (Over.mk f)) (E : D X) :
    let C := derivedLowerShriekUnbounded.{0,0} f j Λ
    (T Y).obj (C.obj E) ≅ (I f) ⋙ (T X).obj E ⋙ C := by
  let Z := j.space
  let i := j.immersion
  let p := j.toBase
  let J := etaleModuleDerivedExtensionByZeroUnbounded.{0,0} Λ i
  let e := Functor.isoWhiskerRight (etaleDerivedProjectionIso.{0,0} Λ i).symm
    ((evaluation _ _).obj E)
  let extend : (T Z).obj (J.obj E) ≅ (I i) ⋙ (T X).obj E ⋙ J :=
    tensorSwap Λ Z (J.obj E) ≪≫ e ≪≫
      Functor.isoWhiskerLeft (I i) (Functor.isoWhiskerRight (tensorSwap Λ X E).symm J)
  let pull := (etaleModuleDerivedInverseImageSchemeCompIso.{0,0} Λ i p).symm ≪≫
    etaleModuleDerivedInverseImageCompactificationIso.{0,0} Λ j
  exact properTensorProjection Λ p (J.obj E) ≪≫
    Functor.isoWhiskerLeft (I p) (Functor.isoWhiskerRight extend (R p)) ≪≫
    Functor.isoWhiskerRight pull ((T X).obj E ⋙ J ⋙ (R p))

end DimensionGrowth.Fourier
