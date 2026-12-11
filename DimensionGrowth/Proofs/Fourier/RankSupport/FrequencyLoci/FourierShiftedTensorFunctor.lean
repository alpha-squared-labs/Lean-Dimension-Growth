/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOrientationProjection
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactPushforward
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierSpaceOrientation
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.TorsionProjectionFormula
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.ConstantRingedLeftUnit
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeAffineLineTopLisse
import all DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierSpaceOrientation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopDirectImageRankOne
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.LocallyFreeTensor

/-! Shifted exact tensor isomorphisms natural in the bounded-below parameter. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  etaleModuleInverseImageSheafPullbackMonoidal
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
attribute [local instance] RingedSite.hasSheafCompose_forget₂_ringCat additive_etaleModulesEquivalence
  Stacks.SheafOfModules.Tensor.sheafTensorObjAdditiveLocal
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ

variable (k Λ A : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ] [CommRing A] [Algebra k A]
local notation "W" => Spec (.of A)
local notation "V" m => Spec (.of (MvPolynomial (Fin m) A))
local notation "p" m => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "Sh" X => EtaleModules.{0,0} Λ X
local notation "S" X:arg n:arg => DerivedCategory.singleFunctor (Sh X) n
local notation "T" X => etaleDerivedTensor.{0,0} Λ X

open Stacks.DerivedTensor.RingedSite in
/-- Tensoring a variable bounded-below complex with a coefficient sheaf in
degree n is the exact tensor functor followed by the shift [-n]. -/
def shiftedExactTensorFunctor (X : Scheme.{0}) (N : Sh X) (ex : IsExactTensorRight Λ N) (n : ℤ) :
    DerivedCategory.Plus.ι ⋙ (T X).obj ((S X n).obj N) ≅
      etaleModuleDerivedTensorRight Λ N ex ⋙ DerivedCategory.Plus.ι ⋙ shiftFunctor _ (-n) := by
  let E := etaleDerivedEquivalence.{0,0} Λ X
  let A₀ := E.functor.obj ((S X 0).obj N)
  let tensor := derivedTensorProductFunctor (etaleRingedSite.{0,0} Λ X).O
  let prod := canonicalDerivedTensorProduct (etaleRingedSite.{0,0} Λ X).O
  letI : (etaleDerivedEquivalence.{0,0} Λ X).functor.CommShift ℤ := inferInstanceAs ((etaleModulesEquivalence.{0,0} Λ X).functor.mapDerivedCategory.CommShift ℤ)
  letI : (etaleDerivedEquivalence.{0,0} Λ X).inverse.CommShift ℤ := inferInstanceAs ((etaleModulesEquivalence.{0,0} Λ X).inverse.mapDerivedCategory.CommShift ℤ)
  letI : ∀ Y, (tensor.flip.obj Y).CommShift ℤ := fun Y ↦ prod.commShift_left Y
  let s := ((DerivedCategory.singleFunctors (Sh X)).shiftIso (-n) n 0 (by omega)).app N
  let moved := E.functor.mapIso s.symm ≪≫ (E.functor.commShiftIso (-n)).app _
  let shift : tensor.obj (A₀⟦-n⟧) ≅ tensor.obj A₀ ⋙ shiftFunctor _ (-n) := by
    refine NatIso.ofComponents (fun Y ↦ ((tensor.flip.obj Y).commShiftIso (-n)).app A₀) ?_
    intro Y Y' g
    have : NatTrans.CommShift (tensor.flip.map g) ℤ := prod.commShift₂.commShift_flip_map g
    exact (NatTrans.shift_app_comm (tensor.flip.map g) (-n) A₀).symm
  let cmp : (T X).obj ((S X n).obj N) ≅ (T X).obj ((S X 0).obj N) ⋙ shiftFunctor _ (-n) :=
    Functor.isoWhiskerLeft E.functor
      (Functor.isoWhiskerRight (tensor.mapIso moved ≪≫ shift) E.inverse ≪≫
        Functor.isoWhiskerLeft (tensor.obj A₀) (E.inverse.commShiftIso (-n)))
  exact Functor.isoWhiskerLeft DerivedCategory.Plus.ι cmp ≪≫
    Functor.isoWhiskerRight (etaleDerived_exactTensorIso Λ X N ex) (shiftFunctor _ (-n))

end DimensionGrowth.Fourier
