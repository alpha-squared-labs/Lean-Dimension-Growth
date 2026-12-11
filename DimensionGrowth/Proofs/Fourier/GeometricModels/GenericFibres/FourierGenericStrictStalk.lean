/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictDerivedSections
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericStrictCurve
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSurfaceProjectionStalks

/-! Reduction of the generic stalk vanishing for a finite surface projection to
the affine Čech complexes of the strict-local inverse images of injectives. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {A K R Ω : Type} [CommRing A] [IsDomain A] [Field K] [NeZero (2 : K)] [CommRing R]
    [Field Ω] [IsSepClosed Ω] (b : Spec (.of A) ⟶ Spec (.of K)) {T : Scheme.{0}}
    (p : T ⟶ Spec (.of A[X])) [IsFinite p] (t : Spec (.of Ω) ⟶ Spec (.of A))
    (generic : t default = genericPoint (Spec (.of A)))
local notation "r" => p ≫ Spec.map (CommRingCat.ofHom (C : A →+* A[X]))
local notation "s" => ((Over.pullback (r)).mapCone (EtaleBaseChange.chartOverCone t)).pt.hom
local notation "M" => ModuleCat.{0} R

include b generic in
/-- At the generic point there is just one remaining geometric condition:
strict-local pullback of injectives is acyclic on the affine Čech charts. -/
theorem fourierFiniteModel_genericStalk_of_cech (a q : ℕ) (high : 1 < q)
    (F : Sheaf T.smallEtaleTopology M) (ann : 2^a • 𝟙 F = 0)
    (cech : ∀ (I : Sheaf T.smallEtaleTopology M) [Injective I],
      EtaleCech.affineCechAcyclic R ((arithmeticPullback (s) M).obj I)) :
    IsZero ((Scheme.pointSmallEtale t).sheafFiber.obj (((push (r) R).rightDerived q).obj F)) := by
  have : IsAffine T := isAffine_of_isAffineHom p
  let U := arithmeticPullback (s) M
  let e := (EtaleField.strictDirectImageCohomologyOfCech t (r) cech q).app F
  have bound := fourierFiniteModel_strictGenericBinaryBound b p t generic a
  have sub := fourierModuleCohomology_zero_of_annihilator (U.obj F) bound (coefficientAnnihilator_map U ann) high
  exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr
    (EndpointOrthogonality.geometricModuleDerivedSections (U.obj F) q).addCommGroupIsoToAddEquiv.injective.subsingleton) e
end DimensionGrowth
