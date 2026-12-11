/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseParameters
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseCompactFibre
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatCoordinateProjection
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.IndependenceCoefficientUniverse

/-! Base change of the actual Artin–Schreier phase and its compact direct
image at a coefficient point of Deligne's polynomial family. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology Stacks.Frobenius
open DimensionGrowth.PhasePair
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
attribute [local instance] HasDerivedCategory.standard hasSheafify_etaleModules_fourierKernel
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
variable (k : Type) [Field k] [Fintype k] (m d : ℕ)
local notation "R" => CoeffRing k m d
local notation "A" => Poly (R) m
local notation "X₀" => Spec (CommRingCat.of (Poly k m))
local notation "π" => Spec.algebraMap (R) (A)
local notation "f" => Spec.algebraMap k (Poly k m)
variable (F : Poly k m)
local notation "v" => coordinateSpec k (coefficients k m d F)
local notation "u" => coordinateSpec k (mapAlgHom (σ := Fin m) (coefficients k m d F))

omit [Fintype k] in
theorem phaseCoefficientSquare : IsPullback (u) (f) (π) (v) := by
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map
      (coefficients k m d F).toRingHom (Fin m))).flip

variable (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
  (x : GeometricPoint (Spec (.of (Poly (CoeffRing k m d) m))))
  (z : GeometricPoint (Spec (.of (Poly k m))))
  (jc : CompactificationOf (Over.mk (Spec.algebraMap (CoeffRing k m d) (Poly (CoeffRing k m d) m))))
  (jF : CompactificationOf (Over.mk (Spec.algebraMap k (Poly k m))))

theorem familyTotal_size : B.Contains (Spec (.of (A))) :=
  (schemeSizeBelow_spec_iff B.aleph0_lt_cutoff _).2 (Cardinal.mk_le_aleph0.trans_lt B.aleph0_lt_cutoff)

local instance : ConnectedSpace (Spec (.of (A))) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (A)))
local instance : ConnectedSpace (X₀) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (Poly k m)))
local instance : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
local instance : LocallyOfFiniteType (f) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

local notation "G" => phaseLevelSheaf Λ ψ B (familyTotal_size k m d B) x (universalPhase k m d)
local notation "L" => phaseLevelSheaf Λ ψ B (schemeSizeBelow_spec_mvPolynomial k B (Fin m)) z F

/-- The universal finite phase sheaf specializes to the original one,
at any choice of base points on the two affine spaces. -/
def phaseCoefficientSheafIso (deg : F.totalDegree ≤ d) : (etaleModuleInverseImage.{0,0} Λ (u)).obj (G) ≅ (L) := by
  have e := (phaseLevelSheaf_pullback Λ ψ B (schemeSizeBelow_spec_mvPolynomial k B (Fin m)) z
    (familyTotal_size k m d B) x (mapAlgHom (σ := Fin m) (coefficients k m d F)) (universalPhase k m d)).some
  change _ ≅ phaseLevelSheaf Λ ψ B _ z (MvPolynomial.map (coefficients k m d F).toRingHom (universalPhase k m d)) at e
  rwa [specialize_universalPhase k m d F deg] at e

abbrev familyCompactImage (i : ℤ) := relativeCompactCohomology Λ (π) jc (G) i

/-- The coefficient-point fibre of the whole compact direct image in degree
i is the arithmetic compact cohomology sheaf of F. -/
def coefficientCompactImageIso (deg : F.totalDegree ≤ d) (i : ℤ) :
    (etaleModuleInverseImage.{0,0} Λ (v)).obj (familyCompactImage k m d Λ ψ B x jc i) ≅
      relativeCompactCohomology Λ (f) jF (L) i := by
  let sq := phaseCoefficientSquare k m d F
  let D := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ (X₀)) 0
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of k))) i
  let W := D.obj (L)
  let e := (derivedLowerShriekCompactificationIsoUniv (f) (jc.baseChange sq) jF Λ).app
    ⟨W,isTorsionPlus_of_finite Λ (X₀) W⟩
  exact (relativeCompactBaseChangeIso Λ jc sq (G) i).symm ≪≫
    H.mapIso ((derivedLowerShriek.{0,0} (f) (jc.baseChange sq) Λ).mapIso
      (D.mapIso (phaseCoefficientSheafIso k m d F Λ ψ B x z deg)) ≪≫ e)

end DimensionGrowth.WeilDeformation
