/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineDomainFiniteModels

/-! Ordinary cohomology of a polynomial line relative to a field with a given binary dimension bound. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (K : Type) [Field K] (d : ℕ) (base : FourierAnnihilatorBound (Spec (.of K)) 2 d)
local notation "B" => Spec (.of K[X])
local notation "Ab₁" => AddCommGrpCat.{1}
local notation:max "C₂" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) Ab₁).obj (AddCommGrpCat.of (ULift.{1} (ZMod 2)))
local notation "jₚ" t:arg => Spec.map (CommRingCat.ofHom (algebraMap K[X] (Localization.Away t)))
include base in
/-- Removing the finite zero scheme of a polynomial induces an isomorphism
from the extension by zero in degree d+2 when the field has binary dimension at most d. -/
theorem fourierLine_counit_of_fieldBound (t : K[X]) (nz : t ≠ 0)
    (F : Sheaf (B).smallEtaleTopology Ab₁) (ann : 2 • 𝟙 F = 0) :
    Function.Bijective (Sheaf.H.map ((extensionByZeroAdj.{0,0} (jₚ t)).counit.app F) (d+2)) := by
  let I : Ideal K[X] := Ideal.span {t}
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : Module.Finite K (K[X] ⧸ I) := Module.Finite.of_basis (AdjoinRoot.powerBasisAux nz)
  let f := Spec.algebraMap K (K[X] ⧸ I)
  have : IsFinite f := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  refine fourierClosedSupport_counitBijective i (jₚ t) ?_ F (d+1) ?_
  · change Set.range (PrimeSpectrum.comap (algebraMap K[X] (Localization.Away t))) = (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)))ᶜ
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away t) t,PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    exact congrArg (fun Z : Set (PrimeSpectrum K[X]) ↦ Zᶜ) (PrimeSpectrum.zeroLocus_span ({t} : Set K[X])).symm
  · intro q hq
    have := etaleAbelianInverseImage_additive.{0,0} i
    have hz := coefficientAnnihilator_map (etaleAbelianInverseImage.{0,0} i) ann
    apply base.finite f _ hz
    rcases hq with rfl | hq
    · omega
    · have := Set.mem_singleton_iff.mp hq
      omega

include base in
/-- A binary bound on the field reduces the next degree on the polynomial
line to constant binary cohomology of its finite surjective models. -/
theorem fourierLine_bound_of_field_and_finiteModels
    (models : ∀ {T : Scheme.{0}} (p : T ⟶ (B)) [IsFinite p] [Surjective p], Subsingleton (Sheaf.H.{1} (C₂ T) (d+2))) :
    FourierAnnihilatorBound (B) 2 (d+1) := by
  exact fourierAffineDomain_binaryBound_of_finiteModels K[X] (d+1)
    (fourierLine_counit_of_fieldBound K d base) models
end DimensionGrowth
