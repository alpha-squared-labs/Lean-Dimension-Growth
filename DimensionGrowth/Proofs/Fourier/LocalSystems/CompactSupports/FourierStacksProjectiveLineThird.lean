/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveLineGeometricFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineHigherUniverse

/-! The proper cohomology comparison for the plane in the coefficient universe of Stacks Project,
Lemma 59.92.2, and its application to `Claim.fourierSupport`. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (k : Type) [Field k]
local notation "A" => Polynomial k
local notation "P" => projectiveLine A
local notation "g" => (projectiveLine A ↘ Spec (CommRingCat.of (Polynomial k)))

/-- The restriction of Stacks 095U to the projective line over k[s], in
degree three and in the abelian coefficient universe of the pinned Stacks theorem. -/
def FourierProjectiveLineStacksThird : Prop :=
  ∀ G : Sheaf (P).smallEtaleTopology AddCommGrpCat.{1},
    Stacks.Torsion.torsionSheafProperty (P).smallEtaleTopology G →
      IsZero (((etaleAbelianDirectImage.{0,0} (g)).rightDerived 3).obj G)

theorem fourierProjectiveLine_properThird_of_stacks (proper : FourierProjectiveLineStacksThird k) :
    FourierProjectiveLineProperThird k := by
  intro G
  apply (EndpointOrthogonality.moduleHigher_largeAbelian_zero_iff (g) G 3).mpr
  exact proper _ (coefficientAnnihilator_liftedTorsion G 2 (by decide)
    (coefficientAnnihilator_of_ring G (ZMod.natCast_self 2)))

/-- The proper relative bound in Stacks' original universe supplies the entire affine-plane input
of `Claim.fourierSupport`. -/
theorem fourierAffinePlane_binaryBound_of_stacksProperThird [IsAlgClosed k] [NeZero (2 : k)]
    (proper : FourierProjectiveLineStacksThird k) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) k))) 2 2 :=
  fourierAffinePlane_binaryBound_of_proper k (fourierProjectiveLine_properThird_of_stacks k proper)

/-- The projective-line case of Stacks Tag 095U supplies the plane comparison needed for
`Claim.fourierSupport`. -/
theorem geometricRanks_fourierSupport_of_stacksProperThird (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (plane : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → FourierProjectiveLineStacksThird (Alg k))
    (constant : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteModelConstantCritical (Alg k) (e+3))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport_of_closedStrictThird E ι fourier
    (fun k _ _ odd ↦ by
      have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
        (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
      intro T p _ _ z hz
      exact fourierPlane_closedStrictThird_of_proper (Alg k)
        (fourierProjectiveLine_properThird_of_stacks _ (plane k odd)) p z hz) constant top
end DimensionGrowth
