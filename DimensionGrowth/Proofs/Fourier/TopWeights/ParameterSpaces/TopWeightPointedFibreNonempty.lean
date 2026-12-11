/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticSeedPowers
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleSignedLissityWitness

/-! Nonemptiness of every original fibre of a lisse stratum carrying a
marked point of positive weight multiplicity, even when weights vary. -/
public noncomputable section
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier EllipticArtinSchreier MvPolynomial
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ₀" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
variable {k : Type} [Field k] [Fintype k] {p n b : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (desc : A.definedOver) (size : A.bounded b) (nt : ψ ≠ 1) {i : ℕ}
    {S : Set (Vec (Alg k) p)} (lisse : ConstructibleSignedCompactLissity ι ψ A i S)
    (a : S) (w : ℤ)

include odd desc size nt lisse in
/-- Ordinary compact rank is constant in the stratum. One positive
weight multiplicity therefore rules out every empty geometric fibre. -/
theorem pointedLisseFibre_nonempty (positive : (σ₀).weightRank A ψ a.val i w ≠ 0)
    (z : S) : (A.domain z.val).Nonempty := by
  classical
  obtain ⟨M,weights⟩ := arithmeticSeed_residueSpectrum raw ι A ψ odd desc size nt a.val
  by_contra absent
  have empty := Set.not_nonempty_iff_eq_empty.mp absent
  have low : affineDim (A.domain z.val) ≤ 1 := by
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  have zero := (lisse.constantRanks ι ψ raw a z).trans
    ((geometricRanks_low (raw.withBettiGraphRanks ι) ι A ψ z.val i low).trans
      (geometricOpenRanks_empty (raw.withBettiGraphRanks ι) ι A ψ z.val i empty))
  have gone := Multiset.card_eq_zero.mp ((M.card i).trans zero)
  exact positive (by rw [weights i w,gone,Multiset.filter_zero,Multiset.card_zero])

end DimensionGrowth.Deligne
