/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineCoefficientCriticalDegree
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFinitePresentationCritical
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ShriekGeneratorConstructible

/-! In the affine input to `Claim.fourierSupport`, the single critical degree need only be
tested on constructible modules. Apply Stacks 03S8 and 095N to the
finite presentations from 093C, as in the module part of Stacks 03SA. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleSiteComparison EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab₁" => AddCommGrpCat.{1}
variable (X : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X]
local notation "J" => X.smallEtaleTopology

variable (m d : ℕ)
local notation "site" => BigEtaleSite.containing X
local notation "mem" => BigEtaleSite.contains_containing X
local notation "boundX" => (site).obj X (mem)
local notation "J₀" => SmallEtale.topology (site) X (mem)
local notation "Λ" => ULift.{1} (ZMod m)
local notation "M₁" => ModuleCat.{1} (Λ)
local instance fourierConstructibleCriticalHasLimits : HasLimitsOfSize.{0,0} M₁ := hasLimitsOfSizeOfUnivLE _
local notation "equivₘ" => SmallEtale.sheafEquiv (site) X (mem) M₁
local notation "forgetₘ" => sheafCompose (J) (forget₂ M₁ Ab₁)

/-- The group uses the transport of the specified constructible module
to Mathlib's small étale site, with its original scalar ring. -/
@[expose] def FourierConstructibleCriticalTest : Prop :=
  ∀ M : Sheaf (J₀) M₁, IsConstructibleModuleSheaf (site) (boundX) (Λ) M →
    Subsingleton (Sheaf.H.{1} ((forgetₘ).obj ((equivₘ).functor.obj M)) (d+1))

/-- A single constructible critical-degree test controls arbitrary
abelian sheaves annihilated by the same positive integer. -/
theorem fourierAnnihilatorBound_iff_constructibleCritical (pos : 0 < m) :
    FourierAnnihilatorBound X m d ↔ FourierConstructibleCriticalTest X m d := by
  have : NeZero m := ⟨pos.ne'⟩
  have : IsNoetherianRing (Λ) := isNoetherianRing_of_ringEquiv (ZMod m) ULift.ringEquiv.symm
  constructor
  · intro h M _
    let G := (equivₘ).functor.obj M
    have : (forgetₘ).Additive := (forgetₘ).additive_of_preserves_binary_products
    have ann : m • 𝟙 G = 0 := by
      apply (sheafToPresheaf (J) M₁).map_injective
      ext U x
      change m • x = 0
      have hm : (m : Λ) = 0 := ULift.ext (ZMod.natCast_self m)
      rw [← Nat.cast_smul_eq_nsmul (Λ), hm, zero_smul]
    exact h _ (coefficientAnnihilator_map (forgetₘ) ann) _ (by omega)
  · intro test
    apply fourierAnnihilatorBound_of_zmodCritical m d pos
    apply (fourierZModCritical_iff_finitePresentationCritical X m d pos).mpr
    intro M presentation
    apply test M
    have : CompactSpace (boundX).obj := ‹CompactSpace X›
    have : QuasiSeparatedSpace (boundX).obj := ‹QuasiSeparatedSpace X›
    apply isConstructibleModuleSheaf_of_hasFiniteShriekPresentation (site) (boundX) (Λ)
      (IsQCQSEtaleObject (site) (boundX)) _ M presentation
    intro U hU
    have : CompactSpace U.obj.left.obj := hU.1
    have : QuasiSeparatedSpace U.obj.left.obj := hU.2
    exact isConstructibleModuleSheaf_moduleShriekConstant (site) (boundX) (Λ) U

/-- Fourier rank support with the affine input tested only on constructible binary coefficients on
each standard affine space. -/
theorem geometricRanks_fourierSupport_of_constructibleCritical (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (spaces : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e : ℕ,
      FourierConstructibleCriticalTest (Spec (.of (MvPolynomial (Fin (e+2)) (Alg k)))) 2 (e+2))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e,
      FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) : Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport_of_affineBinaryBound E ι fourier
    (fun k _ _ odd e ↦ (fourierAnnihilatorBound_iff_constructibleCritical _ 2 (e+2) (by decide)).mpr
      (spaces k odd e)) top

end DimensionGrowth
