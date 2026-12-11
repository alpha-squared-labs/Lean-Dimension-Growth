/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralPatternParameters
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierLisseStratification

/-! Construct the generic lisse open one integral coefficient format at a time. The maximum of the
degree bounds precedes the field, coefficient point, component and character. -/
public noncomputable section
namespace DimensionGrowth.Fourier
open scoped Classical

/-- The input for a single format still concerns the actual étale
realization on every component and the original characteristic-zero ranks. -/
def IntegralFormatGenericLisseModels (E : EtaleData) : Prop :=
  ∀ b c (p n : Fin (b+1)) (s : IntegralPhaseFormats b),
    ∃ u, ∀ (k : Type) [Field k] [Fintype k]
      (θ : MvPolynomial (PhaseParameterVariables p.val n.val b s) ℤ →+* Alg k)
      (A : Phase k p.val n.val) (ψ : AddChar k ℂ), ringChar k ≠ 2 → A.bounded b →
      IntegralPatternPresentsPhase A s θ → ψ ≠ 1 → ∀ i e (S C : Set (Vec (Alg k) p.val)),
      complexity S c → affineDim S = ↑(e : ℕ) → topComponent S C e →
      ∃ U, complexity U u ∧ Nonempty (LisseStalkModel E A ψ i U) ∧ dimAtMost (C \ U) ((e : ℤ)-1)

theorem genericLisseModels_iff_integralFormats (E : EtaleData) :
    GenericLisseModels E ↔ IntegralFormatGenericLisseModels E := by
  constructor
  · intro generic b c p n s
    obtain ⟨u,good⟩ := generic b c
    exact ⟨u,fun k _ _ _ A ψ odd size _ nt ↦ good k p.val n.val A ψ odd size nt⟩
  · intro formats b c
    let I := Fin (b+1) × Fin (b+1) × IntegralPhaseFormats b
    choose u good using fun j : I ↦ formats b c j.1 j.2.1 j.2.2
    refine ⟨Finset.univ.sup u,fun k _ _ p n A ψ odd size nt i e S C cs dim component ↦ ?_⟩
    obtain ⟨s,θ,pres⟩ := boundedPhase_integralPatternFibres A size
    have arities := size.1.1
    let j : I := (⟨p,by omega⟩,⟨n,by omega⟩,s)
    obtain ⟨U,cu,model,rest⟩ := good j k θ A ψ odd size pres nt i e S C cs dim component
    exact ⟨U,cu.enlarge (Finset.le_sup (Finset.mem_univ j)),model,rest⟩

end DimensionGrowth.Fourier
