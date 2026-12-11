/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalParameterOrderCut
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallPrimeOriginalCells
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPrescribedOriginalIntegrals

/-! A single bound, independent of the odd residue characteristic, for all
original signed cell towers and their geometric ranks on a parameter component. -/
public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Prescribed formats may include the tests deciding a relative selector.
One principal cut on the component controls all the genuine cell towers
for the given original character after every further principal restriction. -/
theorem uniformOriginalOrderCells (ι : Coeff →+* ℂ) (b F c : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ), p+n ≤ b → ringChar k ≠ 2 →
      ∀ (s : IntegralPatternFormat F) (θ : IntegralPatternRing (p+n+2) F s →+* Alg k)
        (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ (S C : Set (Vec (Alg k) p)) (r : ℕ),
        complexity S c → affineDim S = r → ∀ top : topComponent S C r,
        let Q : PrimeSpectrum (Poly (Alg k) p) := ⟨vanishingIdeal (Alg k) C,top.2.1⟩
        ∃ d : Poly (Alg k) p, d ∉ Q.asIdeal ∧ d.totalDegree ≤ N ∧
          complexity {z | eval z d ≠ 0} (p+(N+1)+1) ∧
          ∀ H : Poly (Alg k) p, d ∣ H → H ∉ Q.asIdeal →
            ∀ a ∈ s.2, originalParameterCellOrderData s a θ Q H ι ψ := by
  obtain ⟨p₀,M,large⟩ := largePrime_uniformOriginalFormatRefinements b F c
  obtain ⟨D,small⟩ := smallPrime_uniformOriginalFormat ι b F p₀
  refine ⟨max M D,?_⟩
  intro k _ _ p n ar odd s θ ψ nt S C r cs dim top Q
  by_cases big : p₀ < ringChar k
  · obtain ⟨d,nz,deg,_,all⟩ := large k p n ar big s θ S C r cs dim top
    have le := deg.trans (le_max_left M D)
    exact ⟨d,nz,le,principalCut_complexity _ le,fun H div live a ha ↦
      originalParameterCellOrderData_of_cut s a θ Q H ι ψ live odd (Or.inr (all H div live a ha))⟩
  · obtain ⟨d,nz,deg,_,all⟩ := small k p n ar odd (Nat.le_of_not_gt big) s θ ψ nt Q
    have le := deg.trans (le_max_right M D)
    refine ⟨d,nz,le,principalCut_complexity _ le,fun H div live a ha ↦
      originalParameterCellOrderData_of_cut s a θ Q H ι ψ live odd (Or.inl ?_)⟩
    intro V _ _ _ g inside
    exact all a ha V g (fun x ↦ ⟨(inside x).1,fun bad ↦ (inside x).2 ((g x).asIdeal.mem_of_dvd div bad)⟩)

end DimensionGrowth.Fourier
