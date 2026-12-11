/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionCompactAmplitude
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing

/-! On a smooth affine chart, the left nondegeneracy of the finite-level
compact pairing in degrees below the dimension suffices. The ordinary
group in complementary degree vanishes by affine étale vanishing. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
variable {Ω : Type} [Field Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω))
    (j : CompactificationOf (Over.mk f)) (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} ↥(characterOrder ι ψ) X)

/-- Left nondegeneracy on finite coefficient levels. The Tate twist and
dual coefficient sheaf can be chosen separately at each precision. -/
def SectionLowerPairing (N : ℕ) : Prop :=
  ∀ q, 0 < q → q < N → ∀ a : ℕᵒᵖ, ∃ (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) (s : ℕ),
    2^s • 𝟙 G=0 ∧ ∃ (A : AddCommGrpCat.{1})
      (b : ((compactlySupportedCohomologyGroup.{0,0} Ω f j (O) (q:ℤ)).obj
          ((DerivedCategory.Plus.singleFunctor _ (0:ℤ)).obj (T.obj a))) →+
        (Sheaf.H.{1} G (2*N-q) →+ A)), Function.Injective b

theorem multiplierCompactOrderRank_below_of_pairing [IsAffine X] [LocallyOfFiniteType f]
    [IsSepClosed Ω] [NeZero (2:Ω)] {N q : ℕ} (dim : topologicalKrullDim X ≤ N)
    (positive : 0 < q) (small : q < N) (pairing : SectionLowerPairing ι ψ f j T N) :
    multiplierCompactOrderRank ι ψ f j (q:ℤ) T=0 := by
  apply multiplierCompactOrderRank_zero_of_levels
  intro a
  obtain ⟨G,s,ann,A,b,inj⟩ := pairing q positive small a
  have := fourierGeometricAffineVanishing N Ω f dim s G ann (2*N-q) (by omega)
  have := inj.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end DimensionGrowth.BettiPhaseGraph
