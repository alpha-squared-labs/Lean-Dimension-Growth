/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseBoundaryLift

/-! Boundedness of the ringed-site Fourier integrand by finite étale descent. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections Katz BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
  (Λ : Type) [CommRing Λ] [Finite Λ] (r : A) (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ))
  (B : BigEtaleSite.{0}) (hA : schemeSizeBelow B.cutoff (Spec (.of A))) (z : GeometricPoint (Spec (.of A)))
  (o : (finiteEtaleFiberFunctor z).obj (Stacks.ArtinSchreier.cover k A r))
local notation "X₀" => Spec (.of A)
local notation "V₀" => siteObject k r (finiteEtale_fibre k A r).1
local notation "phase" => Stacks.ArtinSchreier.artinSchreierLevelSheaf k A r Λ ψ B hA z o

include order in
/-- The derived tensor by the finite Fourier phase preserves the input's
lower cohomological bound on a normal integral affine chart. -/
theorem phaseRingedTensor_isGE (K : DerivedCategory (EtaleModules.{0,0} Λ (X₀))) (l : ℤ) (lo : K.IsGE l) :
    (((etaleDerivedTensor.{0,0} Λ (X₀)).obj ((DerivedCategory.singleFunctor _ 0).obj (phase))).obj K).IsGE l := by
  let g := (V₀).hom
  have fin : Module.Finite A (Cover k r) := Module.Finite.of_basis (finiteEtale_fibre k A r).2.some
  have : IsFinite g := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k r)))).mpr
    (RingHom.finite_algebraMap.mpr fin)
  let P := etaleModuleDerivedInverseImage.{0,0} Λ g
  let G := Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ g
  let R := etaleModuleDerivedDirectImageUnbounded.{0,0} Λ g
  let ret := phaseFiniteTensorRetract Λ r ψ order B hA z o K
  let cmp := R.mapIso ((liftedPhaseUnitTensorIso Λ (V₀).left).app (P.obj K)) ≪≫ (finiteDerivedDirectImageIso Λ g).app (P.obj K)
  have lower := Functor.isGE_obj_mapDerivedCategory G (P.obj K) l
    (Functor.isGE_obj_mapDerivedCategory (etaleModuleInverseImage.{0,0} Λ g) K l lo)
  apply (DerivedCategory.isGE_iff _ l).2
  intro n hn
  exact ((DerivedCategory.isGE_iff _ l).1 lower n hn).of_retract
    ((ret.trans (Retract.ofIso cmp)).map (DerivedCategory.homologyFunctor _ n))

end DimensionGrowth.Fourier
