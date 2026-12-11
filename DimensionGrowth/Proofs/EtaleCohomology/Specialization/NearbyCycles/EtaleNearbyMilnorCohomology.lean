/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyStrictFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyVanishingFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientFrobenius
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricModuleFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BaseChangeCondition

/-! Cohomology of the actual Stacks variety of vanishing cycles with the
original coefficients. This is the target of the local acyclicity map in 0GJN. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange EtaleSiteComparison Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "secF" V:arg => (sheafSections (Scheme.smallEtaleTopology V) M).obj (op (baseObject V))

/-- Transport of derived sections along a scheme isomorphism, natural
in every morphism of coefficient sheaves. -/
def globalSectionsIsoPullbackNat {V Y : Scheme.{0}} (e : V ≅ Y) (q : ℕ) :
    (secF Y).rightDerived q ≅ arithmeticPullback e.hom M ⋙ (secF V).rightDerived q := by
  let W := Scheme.Etale.mk e.hom
  let d : W ≅ baseObject Y := MorphismProperty.Over.isoMk e (Category.comp_id _)
  exact Functor.rightDerivedIsoOfNatIso ((sheafSections Y.smallEtaleTopology M).mapIso d.op) q ≪≫
    EtaleSlice.etaleObjectCohomologyNat W q

/-- Transport of ordinary module-valued cohomology along a scheme isomorphism. -/
def globalSectionsIsoPullback {V Y : Scheme.{0}} (e : V ≅ Y)
    (F : Sheaf Y.smallEtaleTopology M) (q : ℕ) :
    ((secF Y).rightDerived q).obj F ≅ ((secF V).rightDerived q).obj ((arithmeticPullback e.hom M).obj F) :=
  (globalSectionsIsoPullbackNat e q).app F

variable {U X Z : Scheme.{0}} (j : U ⟶ X) [QuasiCompact j] [QuasiSeparated j] (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z)
local notation "fib" => ((Over.pullback j).mapCone (chartOverCone (z ≫ i))).pt

/-- The qcqs nearby stalk on any identified model over the generic member. -/
def nearbyStalk_modelCohomology {V : Scheme.{0}} (m : V ⟶ U) (e : ((Over.pullback j).mapCone (chartOverCone (z ≫ i))).pt ≅ Over.mk m) (q : ℕ) :
    (Scheme.pointSmallEtale z).sheafFiber.obj ((nearby (R := R) j i F).homology (q : ℤ)) ≅
      ((secF V).rightDerived q).obj ((arithmeticPullback (m ≫ j) M).obj F) := by
  let a := (Over.forget U).mapIso e.symm
  let s := (fib).hom
  let G := (arithmeticPullback j M).obj F
  have w : a.hom ≫ s = m := Over.w e.inv
  let h := ((arithmeticPullbackComp M a.hom s).app G).symm ≪≫
    eqToIso (congrArg (fun v : V ⟶ U ↦ (arithmeticPullback v M).obj G) w) ≪≫
    ((arithmeticPullbackComp M m j).app F).symm
  exact nearbyStalk_strictFibre j i F z q ≪≫ globalSectionsIsoPullback a _ q ≪≫ ((secF V).rightDerived q).mapIso h

local notation "Ab₁" => AddCommGrpCat.{1}
local instance milnorSheafHasExt (Y : Scheme.{0}) : HasExt.{1} (Sheaf Y.smallEtaleTopology Ab₁) := by
  let := Sheaf.locallySmall_of_small.{1,1,0,1,2} Y.smallEtaleTopology Ab₁
  exact hasExt_of_enoughInjectives.{1} _
local notation "liftAb" V:arg => sheafCompose (Scheme.smallEtaleTopology V) AddCommGrpCat.uliftFunctor.{1,0}

/-- All degrees on the original module sheaf, with the large abelian inverse
image and right-derived global sections used in Stacks' local acyclicity map. -/
def nearbyStalk_modelAbelianCohomology {V : Scheme.{0}} (m : V ⟶ U) (e : ((Over.pullback j).mapCone (chartOverCone (z ≫ i))).pt ≅ Over.mk m) (q : ℕ) :
    ↑((Scheme.pointSmallEtale z).sheafFiber.obj ((nearby (R := R) j i F).homology (q : ℤ))) ≃+
      ((Sheaf.Γ V.smallEtaleTopology Ab₁).rightDerived q).obj
        ((smallEtalePullbackAb (m ≫ j)).obj ((liftAb X).obj (underlyingAbelian F))) := by
  let v := m ≫ j
  let G := (arithmeticPullback v M).obj F
  let d := (coefficientLiftArithmeticPullback v).app (underlyingAbelian F) ≪≫
    (liftAb V).mapIso ((arithmeticPullbackForget (R := R) v).app F)
  exact (nearbyStalk_modelCohomology j i F z m e q).toLinearEquiv.toAddEquiv.trans
    ((EndpointOrthogonality.geometricModuleDerivedSections G q).addCommGroupIsoToAddEquiv.trans
    ((smallEtaleClassLift (underlyingAbelian G) q).trans
    (((Sheaf.functorH.{1,1,0,1} V.smallEtaleTopology q).mapIso d.symm).addCommGroupIsoToAddEquiv.trans
    (((Stacks.Cohomology.GlobalSections.rightDerivedΓIsoFunctorH.{0,0,1} V.smallEtaleTopology q).symm.app _).addCommGroupIsoToAddEquiv))))

end DimensionGrowth.EtaleNearbyCycles
