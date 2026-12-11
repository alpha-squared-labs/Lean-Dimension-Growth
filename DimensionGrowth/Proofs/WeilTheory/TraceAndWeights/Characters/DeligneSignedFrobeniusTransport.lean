/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueFibreWeights
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveDualTraceConjugationMultiset

/-! Equivariant finite-field comparisons on the whole cohomology restrict to
the simultaneous additive character and quadratic sign at every degree. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Deligne.PhaseDeckOperators
variable {k : Type} [Field k] (D C : PhaseDeckOperators k)
    (ψ : AddChar k ℂ) (i : ℕ)
    (e : (Fin (D.dimension i) → ℂ) ≃ₗ[ℂ] (Fin (C.dimension i) → ℂ))
    (deck : ∀ g x, e (D.action i g x) = C.action i g (e x))

include deck in
def signedComparison : D.signedSpace ψ i ≃ₗ[ℂ] C.signedSpace ψ i := by
  apply e.ofSubmodules
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv]
  change (∀ g, arithmeticDeckCharacter ψ g • D.action i g (e.symm (e x)) = e.symm (e x)) ↔
    ∀ g, arithmeticDeckCharacter ψ g • C.action i g (e x) = e x
  simp only [e.symm_apply_apply]
  constructor
  · intro h g
    simpa only [map_smul,deck] using congrArg e (h g)
  · intro h g
    apply e.injective
    rw [map_smul,deck,h g]

/-- The Frobenius on the character space is conjugate to the power of
the original signed Frobenius, including multiplicities and nilpotent parts. -/
theorem signedComparison_frobenius (d : ℕ)
    (power : ∀ x, e ((D.frobenius i ^ d) x) = C.frobenius i (e x)) :
    (signedComparison D C ψ i e deck).conj (D.signedFrobenius ψ i ^ d) = C.signedFrobenius ψ i := by
  let c := signedComparison D C ψ i e deck
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := c.surjective y
  apply Subtype.ext
  change e (((D.signedFrobenius ψ i ^ d) (c.symm (c x)) : D.signedSpace ψ i) : _) =
    C.frobenius i (e x)
  rw [c.symm_apply_apply]
  unfold signedFrobenius characterFrobenius
  rw [Module.End.pow_restrict]
  exact power x

private theorem multiset_eq_of_card_and_nonzero {S T : Multiset ℂ}
    (card : S.card = T.card) (hn : S.filter (· ≠ 0) = T.filter (· ≠ 0)) : S = T := by
  classical
  have decomp (W : Multiset ℂ) : W.filter (· ≠ 0) + Multiset.replicate (W.count 0) 0 = W := by
    simpa only [not_not, Multiset.filter_eq'] using Multiset.filter_add_not (· ≠ 0) W
  have hS := congrArg Multiset.card (decomp S)
  have hT := congrArg Multiset.card (decomp T)
  rw [hn] at hS
  simp only [Multiset.card_add,Multiset.card_replicate] at hS hT
  have eq : S.count 0 = T.count 0 := by omega
  exact (decomp S).symm.trans (by rw [hn,eq,decomp])

include deck in
/-- The power law counts every root with multiplicity. The common dimension
of the character spaces also determines the multiplicity of a zero root. -/
theorem signedSpectrum_of_equivariant_power (d : ℕ)
    (power : ∀ x, e ((D.frobenius i ^ d) x) = C.frobenius i (e x)) :
    C.signedSpectrum ψ i = (D.signedSpectrum ψ i).map (· ^ d) := by
  let c := signedComparison D C ψ i e deck
  apply multiset_eq_of_card_and_nonzero
  · rw [Multiset.card_map,signedSpectrum_card,signedSpectrum_card]
    exact c.finrank_eq.symm
  apply Stacks.EtaleCohomology.filter_ne_zero_eq_of_forall_sum_map_pow_eq
  intro N _
  have cp : (c.conj (D.signedFrobenius ψ i ^ d)) ^ N =
      c.conj ((D.signedFrobenius ψ i ^ d) ^ N) := (c.conjRingEquiv.map_pow _ _).symm
  have ht : LinearMap.trace ℂ _ (C.signedFrobenius ψ i ^ N) =
      LinearMap.trace ℂ _ (D.signedFrobenius ψ i ^ (d*N)) := by
    rw [← signedComparison_frobenius D C ψ i e deck d power, cp, LinearMap.trace_conj', ← pow_mul]
  simpa only [signedSpectrum, Stacks.EtaleCohomology.trace_pow_eq_sum_roots_pow,
    Multiset.map_map, Function.comp_def, ← pow_mul] using ht

end DimensionGrowth.Deligne.PhaseDeckOperators
