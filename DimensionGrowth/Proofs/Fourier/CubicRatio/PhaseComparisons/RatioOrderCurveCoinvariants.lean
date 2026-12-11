/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusKernelTranslations
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAffineSchemeGroup
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioProjectiveCompactification
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalWittKernel
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveCompactFiniteness

/-! Top cohomology at each positive precision of the character order on the projective
compactifications of the ratio curves. The torus module may have torsion and its generators can
vary with precision. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommAlgCat Polynomial
  Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth
open ArtinSchreierTwist BettiPhaseGraph DimensionGrowth.Fourier EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 70000

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
local instance (A : Type) [Ring A] (Y : Scheme.{0}) :
    EnoughInjectives (EtaleModules.{0,0} A Y) := etaleModules_enoughInjectives.{0,0} A Y

private theorem traceCoinvariants_of_subsingleton {A G V : Type*}
    [CommRing A] [Group G] [AddCommGroup V] [Module A V]
    (T : Representation A G V) [Subsingleton T.Coinvariants] : Subsingleton (Stacks.Trace.coinvariants T) := by
  let q := Stacks.Trace.coinvariantsMk T
  let l := Representation.Coinvariants.lift T q (fun h ↦ LinearMap.ext fun v ↦
    Stacks.Trace.coinvariantsMk_group_action T h v)
  exact (show Function.Surjective l from fun y ↦ by
    obtain ⟨v,rfl⟩ := (Submodule.mkQ_surjective _) y
    exact ⟨Representation.Coinvariants.mk _ v,rfl⟩).subsingleton

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
variable (B : BigEtaleSite.{0})
variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "A" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "χ" n:arg => originalOrderCharacter ι ψ n

omit [IsAlgClosed K] in
/-- The order of the finite coefficient ring is invertible on an
odd-characteristic geometric curve at every positive precision. -/
theorem ratioOrderLevel_cardUnit (hk : ringChar k ≠ 2) (odd : (2:K) ≠ 0) (n : ℕ) :
    IsUnit ((Nat.card (A n) : ℕ) : K) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero hk⟩
  let lattice : Katz.FiniteCharacterResidue ι ψ := Katz.finiteCharacterResidue ι ψ
  let E := fourierWittOrderLevel lattice hk n
  let := Fintype.ofFinite lattice.S
  have card : Nat.card (A n) = Nat.card lattice.S ^ (n+1) :=
    (Nat.card_congr E.toEquiv).trans (Katz.wittCharacterLevel_card lattice.S n)
  obtain ⟨b,_,hb⟩ := FiniteField.card lattice.S 2
  rw [card,Nat.card_eq_fintype_card,hb,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact ((isUnit_iff_ne_zero.mpr odd).pow _).pow _

section Curve
variable (X₁ : B.Scheme) [ConnectedSpace X₁.obj] (y : GeometricPoint X₁.obj)
    {P : Scheme.{0}} (q : P ⟶ Spec (.of K)) [IsIntegral P] [Smooth q] [IsProper q]
    (dim : topologicalKrullDim P = 1) (j : X₁.obj ⟶ P) [IsOpenImmersion j] (finite : ((Set.range j.base)ᶜ).Finite)

include q dim finite in
/-- On a smooth proper integral compactification of the ratio curve,
scalar translations force H_c² to vanish over the original finite order,
including when the monodromy module has torsion. -/
theorem ratioTorus_orderCompactTwo (hk : ringChar k ≠ 2) (odd : (2:K) ≠ 0) (nt : ψ ≠ 1) (n : ℕ)
    (N : FiniteTypeContinuousModule.{0,1,1} (A n) (EtaleFundamentalGroup X₁.obj y))
    (action : ∀ a : k, ∃ g : EtaleFundamentalGroup X₁.obj y, ∀ v : N.obj.obj.obj.V,
      (N.obj.obj.obj.ρ g).asHom.hom v = (χ n) a • v) :
    Subsingleton ((((etaleModuleGlobalSections.{0,0} (A n) P).rightDerivedPlus (2:ℤ)).obj
      ((etaleModuleExtensionByZero.{0,0} (A n) j).obj ((representationSheaf B X₁ y (A n)).obj N)))) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero hk⟩
  let lattice : Katz.FiniteCharacterResidue ι ψ := Katz.finiteCharacterResidue ι ψ
  let T := finiteTypeContinuousModuleRepresentation (A n) _ N
  have : Subsingleton T.Coinvariants := coinvariants_of_characterScalars (χ n)
    (originalOrderCharacter_sum lattice hk nt n) (originalOrder_cardUnit lattice hk n) T action
  have := traceCoinvariants_of_subsingleton T
  let := Fintype.ofFinite (A n)
  have inv : IsUnit ((Fintype.card (A n) : ℕ) : K) := by
    simpa only [Nat.card_eq_fintype_card] using ratioOrderLevel_cardUnit ι ψ hk odd n
  have : NeZero ((Fintype.card (A n) : ℕ) : K) := ⟨inv.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (Fintype.card (A n))
  exact (representedCompactTwoCoinvariants q dim (A n) B X₁ y inv hζ j finite N).injective.subsingleton
end Curve
end DimensionGrowth
