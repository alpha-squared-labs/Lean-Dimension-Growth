/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityChosenCompactComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleCutTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeFromAlgClosed
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.DerivedPushforwardStalkStrictHenselization

/-! For the actual compact modules defining geometric rank, changing the
compactification reduces to scalar extension on proper curves (Tag 0A59).
Strict localization (Tag 03Q9) is discharged for the original sheaves. -/
@[expose] public noncomputable section
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth
open EtaleLinearHom EtaleCompactSections EllipticArtinSchreier FourierConstructibleCurve
open ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

/-- The curve field-extension assertion alone implies the base change
comparison for arbitrary proper maps in the coefficient universe in use. -/
theorem EndpointOrthogonality.properBaseChange_of_curves (curves : ProperBaseChangeOverAlgClosed.{0,0})
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f] : CohomologyCommutesWithBaseChange.{0,0} f :=
  cohomologyCommutesWithBaseChange_of_isProper_of_algClosed
    (fun _ Y g _ _ s F ↦ isIso_derivedPushforwardStalkToStrictHenselizationSections_single
      (BigEtaleSite.containing Y) (BigEtaleSite.contains_containing Y) g s F) curves f

namespace ConstructiblePhaseModel
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)}
    {v : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) S v)
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "Λ" => Integral k

/-- Keeping the original constructible cut and character, the geometric rank
module can be computed on any prescribed compactification under Tag 0A59. -/
@[no_expose] def compactModuleOnModel_of_curveBaseChange
    (curves : ProperBaseChangeOverAlgClosed.{0,0}) (C : TauCeti.Compactification (Spec.algebraMap Ω (A)))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    letI : Nontrivial (A) := (FourierConstructibleCurve.evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
    M.compactModule odd ι ψ d ≅ (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierIntegralLevelDiagram (k := k) M.phase ⋙ M.cut ⋙ fourierCompactModuleFunctor C.j (Λ) d)) := by
  letI : Nontrivial (A) := (FourierConstructibleCurve.evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  letI : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
  let T := fourierIntegralLevelDiagram (k := k) M.phase ⋙ M.cut
  let N := (fourierAmbientCoverModel (k := k) (K := Ω) M.phase).base
  have ann (t : ℕᵒᵖ) : ∃ m : ℕ, 0 < m ∧ m • 𝟙 (T.obj t) = 0 :=
    ⟨2 ^ t.unop,pow_pos (by decide) _,coefficientAnnihilator_map M.cut
      (fourierIntegralLevelDiagram_annihilator (k := k) M.phase t.unop)⟩
  let e := (EndpointOrthogonality.compactModels_of_baseChange N C T ann (fun q _ ↦ EndpointOrthogonality.properBaseChange_of_curves curves q)
    (fun q _ ↦ EndpointOrthogonality.properBaseChange_of_curves curves q) d).some
  exact (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso e)

end ConstructiblePhaseModel
end DimensionGrowth
