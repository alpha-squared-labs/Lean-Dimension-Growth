/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicCompactSupport

/-! Outer cohomological degrees of the actual compact section tower,
for any compactification. Degreewise vanishing is preserved by the
original inverse limit and by extension to the character field. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
open scoped Classical
set_option maxHeartbeats 200000
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
local instance {R : Type} [CommRing R] : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} R) :=
  (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R:=R)).has_limits_of_shape ℕᵒᵖ

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Fχ" => ↥(characterCoefficientField ι ψ)
local notation "single" R:arg X:arg => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X) (0:ℤ)
variable {Ω : Type} [Field Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω))
    (j : CompactificationOf (Over.mk f)) (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} ↥(characterOrder ι ψ) X)

theorem multiplierCompactOrderRank_zero_of_levels (q : ℤ)
    (zero : ∀ a : ℕᵒᵖ, IsZero ((compactlySupportedCohomologyGroup.{0,0} Ω f j (O) q).obj
      ((single (O) X).obj (T.obj a)))) : @multiplierCompactOrderRank k _ _ ι ψ Ω _ X f j q T=0 := by
  let G := T ⋙ (single (O) X) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω f j (O) q
  have z : IsZero (limit G) := (limit.isLimit G).isZero_pt ((Functor.isZero_iff G).mpr zero)
  let W := ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
  let : Subsingleton (W.obj (limit G)) := ModuleCat.subsingleton_of_isZero (W.map_isZero z)
  exact Module.finrank_zero_of_subsingleton (R:=Fχ) (M:=W.obj (limit G))

theorem multiplierCompactOrderRank_negative (q : ℤ) (low : q<0) :
    @multiplierCompactOrderRank k _ _ ι ψ Ω _ X f j q T=0 := by
  exact multiplierCompactOrderRank_zero_of_levels ι ψ f j T q (fun a ↦
    isZero_compactlySupportedCohomologyGroup_single_of_neg Ω f j (O) (T.obj a) q low)

theorem multiplierCompactOrderRank_above [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [IsSepClosed Ω] [NeZero (2:Ω)]
    {N d : ℕ} (dim : topologicalKrullDim X≤N) (high : 2*N<d)
    (small : ∀ a : ℕᵒᵖ,∃ (G : ModSheaf X (O)) (m : ℕ),2^m • 𝟙 G=0 ∧
      Nonempty ((sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))).obj G ≅ T.obj a)) :
    @multiplierCompactOrderRank k _ _ ι ψ Ω _ X f j (d:ℤ) T=0 := by
  apply multiplierCompactOrderRank_zero_of_levels
  intro a
  obtain ⟨G,m,ann,⟨e⟩⟩ := small a
  let zero := fourierCompactCohomology_above_dimension j.immersion j.toBase G ann dim high
  have zg : IsZero ((fourierCompactModuleFunctor j.immersion (O) d).obj G) := by
    exact @ModuleCat.isZero_of_subsingleton _ _ _ zero
  have cmp := (EndpointOrthogonality.compactModuleComparison (O) Ω f j d).app G
  let H := (single (O) X) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω f j (O) (d:ℤ)
  exact (((ModuleCat.uliftFunctor.{1,0} (O)).map_isZero zg).of_iso cmp.symm).of_iso (H.mapIso e).symm

end DimensionGrowth.BettiPhaseGraph
