/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineProperComparison

/-! Transport the full proper-square isomorphism in the Stacks coefficient
universe back to the original underlying small étale sheaves. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab" => AddCommGrpCat.{0}
local notation "Big" => AddCommGrpCat.{1}
local notation "L" X:arg => sheafCompose (Scheme.smallEtaleTopology X) AddCommGrpCat.uliftFunctor.{1,0}
attribute [local instance] largeSheafify largeInjectives largePushAdditive
local instance : HasLimitsOfSize.{0,0} Big := hasLimitsOfSizeOfUnivLE _
local instance : HasColimitsOfSize.{0,0} Big := hasColimitsOfSizeOfUnivLE _
variable {X Y X' Y' : Scheme.{0}} (p : X ⟶ Y) (g : Y' ⟶ Y) (a : X' ⟶ X) (b : X' ⟶ Y')
    {Λ : Type} [CommRing Λ] (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) (d : ℕ)
local notation "M" => ModuleCat.{0} Λ
local notation "pb" f:arg => arithmeticPullback f Ab
local notation "U" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (forget₂ M Ab)
local notation "H" f:arg => (push f Λ).rightDerived d
local notation "HB" f:arg => (abelianEtalePush f).rightDerived d

private def liftInverse {A B : Scheme.{0}} (f : A ⟶ B) (G : Sheaf B.smallEtaleTopology Ab) :
    (L A).obj ((pb f).obj G) ≅ (stacksAbelianPullback f).obj ((L B).obj G) :=
  smallEtaleInverseCoefficientLift f G ≪≫
    (Functor.sheafPullbackConstruction.sheafPullbackIso (etaleBaseChange f) Big
      B.smallEtaleTopology A.smallEtaleTopology).app _

/-- Raising the coefficient universe identifies the two types of degreewise
comparison isomorphisms, including the surviving higher direct image. -/
@[no_expose] def moduleHigherUnderlyingComparisonEquiv :
    ((pb g).obj (underlyingAbelian ((H p).obj F)) ≅
      underlyingAbelian ((H b).obj ((arithmeticPullback a M).obj F))) ≃
    ((stacksAbelianPullback g).obj (((stacksAbelianPush p).rightDerived d).obj
      ((L X).obj (underlyingAbelian F))) ≅ ((stacksAbelianPush b).rightDerived d).obj
      ((stacksAbelianPullback a).obj ((L X).obj (underlyingAbelian F)))) := by
  let E := underlyingAbelian F
  let v := (moduleHigherUnderlyingIso p F d)
  let w := moduleHigherUnderlyingIso b ((arithmeticPullback a M).obj F) d
  let R := (stacksAbelianPush b).rightDerived d
  let left := (L Y').mapIso ((pb g).mapIso v) ≪≫ liftInverse g ((HB p).obj E) ≪≫
    (stacksAbelianPullback g).mapIso ((smallEtaleHigherCoefficientLift p d).app E)
  let right := (L Y').mapIso (w ≪≫ (HB b).mapIso ((arithmeticPullbackForget a).app F).symm) ≪≫
    (smallEtaleHigherCoefficientLift b d).app ((pb a).obj E) ≪≫ R.mapIso (liftInverse a E)
  exact (Functor.FullyFaithful.ofFullyFaithful (L Y')).isoEquiv.trans (Iso.isoCongr left right)

/-- Descend the given proper-square comparison to the original underlying
abelian sheaves. -/
@[no_expose] def moduleHigherUnderlying_of_largeComparison
    (cmp : largeAbelianProperComparison p g a b F d) :
    (pb g).obj (underlyingAbelian ((H p).obj F)) ≅
      underlyingAbelian ((H b).obj ((arithmeticPullback a M).obj F)) :=
  (moduleHigherUnderlyingComparisonEquiv p g a b F d).symm (Classical.choice cmp)

end DimensionGrowth.EndpointOrthogonality
