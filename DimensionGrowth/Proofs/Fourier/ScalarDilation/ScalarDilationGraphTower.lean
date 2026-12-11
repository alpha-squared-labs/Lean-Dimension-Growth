/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderMaskPullback
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.IndependenceCoefficientUniverse

/-! Naturality of the complete selected positive-precision order tower under
a change of signed coordinates over a fixed parameter base. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.ScalarDilation
open DimensionGrowth.Fourier Deligne BettiPhaseGraph KummerSign EtaleLinearHom EllipticArtinSchreier EtaleCompactSections
open ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {k A R : Type} [Field k] [Fintype k] [CommRing A] [CommRing R] [Nontrivial A] [Nontrivial R]
    [IsNoetherian (Spec (.of R))] [Algebra k A] [Algebra k R] (φ : A →+* R) (base : ∀ c, φ (algebraMap k A c) = algebraMap k R c)
    (r u : A) (r' u' : R) (hr : φ r = r') (hu : φ u = u')
    (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale R (Cover u'))
    (T : OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Λ" => Integral k
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "p" => Spec.map (CommRingCat.ofHom φ)
local notation "pb" s:arg => etaleModuleInverseImage.{0,0} (O) s
local notation "pull" => arithmeticPullback (p) (ModuleCat.{0} (O))
local notation "up" Y:arg => sheafCompose (Scheme.smallEtaleTopology Y) (ModuleCat.uliftFunctor.{1,0} (O))
local notation "X" => Spec (.of A)
local notation "Y" => Spec (.of R)
local notation "sgn" v:arg e:arg => (extendCoeff _ (π)).obj (signSheaf v e (Λ))
local notation "D" b:arg v:arg e:arg => orderTraceDiagram ι ψ k b ⋙ tensorCoefficientRight (sgn v e)
local notation "old" => selectedOrderDiagram r u T ι ψ et
local notation "new" => selectedOrderDiagram r' u' (T.pull (p)) ι ψ et'

include base hr hu odd in
/-- The isomorphism of selected order diagrams intertwines every reduction
map, for arbitrary relative trees and compatible phase and unit functions. -/
def graphSelectedTower_baseChange : (old) ⋙ (pb (p)) ≅ (new) := by
  let raw := signedTower (k:=k) r u et
  let e : (D r u et) ⋙ (pull) ≅ (D r' u' et') :=
    Functor.isoWhiskerRight (signedPrecision_smallOrderIso ι ψ r u et odd).symm (pull) ≪≫
    Functor.isoWhiskerLeft raw (extendCoeffPullbackIso (p) (π)) ≪≫
    Functor.isoWhiskerRight (signedTower_baseChange φ base r u r' u' hr hu et et') (extendCoeff (Y) (π)) ≪≫
    signedPrecision_smallOrderIso ι ψ r' u' et' odd
  exact Functor.isoWhiskerLeft (positivePrecision ⋙ (D r u et) ⋙ T.selector (O)) (liftedModuleInverseImage (O) (p)) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (positivePrecision ⋙ (D r u et)) (T.selectorBaseChange (p) (O))) (up (Y)) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft positivePrecision e) ((T.pull (p)).selector (O) ⋙ (up (Y)))

include base hr hu odd in
/-- A cartesian change of source over the identity induces an isomorphism
of the full compact direct-image towers in the designated compactifications. -/
def graphSelectedCohomology_cartesian (B : BigEtaleSite.{0}) (Z : B.Scheme) [CompactSpace Z.obj] [QuasiSeparatedSpace Z.obj]
    (f : (X) ⟶ Z.obj) (g : (Y) ⟶ Z.obj) [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    (square : IsPullback (p) g f (𝟙 Z.obj)) (J : CompactificationOf (Over.mk f)) (K : CompactificationOf (Over.mk g))
    (i : ℕ) :
    selectedOrderCohomology r u T ι ψ et B Z f J i ≅
      selectedOrderCohomology r' u' (T.pull (p)) ι ψ et' B Z g K i := by
  let tors := selectedOrderDiagram_torsion r u T ι ψ et
  let ntors := selectedOrderDiagram_torsion r' u' (T.pull (p)) ι ψ et'
  let iso := graphSelectedTower_baseChange φ base r u r' u' hr hu et et' T ι ψ odd
  let e := integralCompactDiagram_baseChange (O) J square (old) tors i
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (O) Z.obj) (i:ℤ)
  let lift := (isTorsionPlus.{0,0} (O) (Y)).lift ((new) ⋙ DerivedCategory.Plus.singleFunctor _ 0) ntors
  let c := Functor.isoWhiskerRight (Functor.isoWhiskerLeft lift
    (derivedLowerShriekCompactificationIsoUniv g (J.baseChange square) K (O))) H
  let row : ((old) ⋙ lowerShriekHomology (O) f J i) ⋙ (pb (𝟙 Z.obj)) ≅
      (new) ⋙ lowerShriekHomology (O) g K i :=
    e ≪≫ Functor.isoWhiskerRight iso (multiplierCompactDegree (O) g (J.baseChange square) i) ≪≫ c ≪≫
      Functor.isoWhiskerLeft (new) (lowerShriekHomologyIsoSingle (O) g K i).symm
  let endBase := (SmallEtale.sheafEquiv B Z.obj Z.property (ModuleCat.{1} (O))).inverse
  let V := (new) ⋙ lowerShriekHomology (O) g K i
  exact Functor.isoWhiskerRight (row ≪≫ V.rightUnitor.symm ≪≫ (Functor.isoWhiskerLeft V (etaleModuleInverseImageIdIso.{0,0} (O) Z.obj)).symm)
    endBase

end DimensionGrowth.ScalarDilation
