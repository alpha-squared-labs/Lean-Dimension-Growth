/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalitySignedProgressionTrace
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOriginalScalars
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialFibreRealization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.AffineLineOpenPointCount

/-! Apply the progression criterion to the actual arithmetic compact
spectrum of a polynomial phase without parameters. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EllipticArtinSchreier BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] [Fintype k]

private theorem nullary_degree {L : Type} [Field L] [Fintype L] [Algebra k L]
    (j : L →ₐ[k] Alg k) : parameterExtensionDegree j (0 : Vec L 0) = Module.finrank k L := by
  let t := extendVec j.toRingHom (0 : Vec L 0)
  have field : parameterResidueField t = ⊥ := by
    rw [parameterResidueField,Set.range_eq_empty,IntermediateField.adjoin_empty]
  have q : Fintype.card (parameterResidueField t) = Fintype.card k :=
    Fintype.card_congr (((IntermediateField.equivOfEq field).trans (IntermediateField.botEquiv k (Alg k))).toEquiv)
  apply (Nat.pow_right_injective (Fintype.one_lt_card (α:=k)))
  have card := parameterResidue_card_pow j (0 : Vec L 0)
  change Fintype.card (parameterResidueField t) ^ _ = _ at card
  rw [q] at card
  exact card.trans Module.card_eq_pow_finrank

private theorem alternating_sum_bound (d : ℕ) (roots : ℕ → Multiset ℂ) {C R : ℝ}
    (hp : 0 < R) (hc : 0 ≤ C) (m : ℕ) (hm : 0 < m) (N : ℕ)
    (bound : ∀ n ≥ N, ‖alternatingRootPowers d (m*n+1) roots‖≤C*R^(m*n+1)) :
    ‖alternatingRootPowers d 1 roots‖ ≤ (∑ i ∈ Finset.range (2*d+1), (roots i).card : ℕ)*R := by
  classical
  let J := (i : Fin (2*d+1)) × (roots i : Type)
  let a (u : J) : ℂ := u.2
  let sign (u : J) : ℂ := (-1:ℂ)^u.1.val
  have tr (p : ℕ) : (∑ u : J, sign u * a u^p) = alternatingRootPowers d p roots := by
    change (∑ u : (i : Fin (2*d+1)) × (roots i : Type), _) = _
    rw [Fintype.sum_sigma,alternatingRootPowers,←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ x : roots i.val, (-1:ℂ)^i.val * (x:ℂ)^p) = _
    rw [← Finset.mul_sum,Finset.sum_eq_multiset_sum]
    exact congrArg ((-1:ℂ)^i.val*·) (congrArg Multiset.sum (Multiset.map_univ (roots i) (·^p)))
  have card : Fintype.card J = ∑ i ∈ Finset.range (2*d+1), (roots i).card := by
    rw [←Fin.sum_univ_eq_sum_range]
    simp [J,Fintype.card_sigma,Multiset.card_coe]
  have b := firstTrace_of_progressionGrowth a sign (fun u ↦ by simp [sign,norm_pow]) hp hc m hm N
    (fun n hn ↦ (tr (m*n+1)) ▸ bound n hn)
  rw [←tr 1]
  simpa only [pow_one,card] using b

/-- An original-field phase with an infinite constructible polynomial
support and no parameters satisfies the sharp Betti-number bound as soon
as its actual traces have eventual growth along one progression through 1. -/
theorem polynomialPhase_firstTrace_of_progression (seed : EtaleData) (ι : Coeff →+* ℂ) {n : ℕ}
    (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ)
    (odd : ringChar k≠2) (nt : ψ≠1) (inf : S.Infinite)
    (desc : (polynomialPhase S P).definedOver) {b : ℕ} (size : (polynomialPhase S P).bounded b)
    {C R : ℝ} (hp : 0 < R) (hc : 0 ≤ C) (m : ℕ) (hm : 0 < m) (N : ℕ)
    (bound : ∀ l ≥ N, ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L]
      (j : L →ₐ[k] Alg k), Module.finrank k L=m*l+1 → ‖extensionSum (polynomialPhase S P) j ψ 0‖≤C*R^(m*l+1)) :
    let H := (seed.withBettiGraphRanks ι).withGeometricRanks ι
    ‖extensionSum (polynomialPhase S P) (Algebra.ofId k (Alg k)) ψ 0‖ ≤
      (∑ i ∈ Finset.range (2*n+1), H.rank (polynomialPhase S P) ψ 0 i : ℕ)*R := by
  classical
  let A := polynomialPhase S P
  let t := (0 : Vec (Alg k) 0)
  let v := geometric P
  have urep : represents (1 : Poly (Alg k) n) (A.domain t) (A.unit t) := fun _ _ ↦ map_one _
  obtain ⟨M⟩ := Deligne.polynomialFibreSpectrum seed ι (polynomialFibreSpectra seed ι) A ψ odd desc size nt t inf
    v 1 (fun _ _ ↦ rfl) urep
  have tr {L : Type} [Field L] [Fintype L] [Algebra k L] (j : L →ₐ[k] Alg k) :
      extensionSum A j ψ 0 = alternatingRootPowers n (Module.finrank k L) M.roots := by
    unfold alternatingRootPowers
    rw [←nullary_degree j]
    exact M.trace L j 0 (Subsingleton.elim _ _)
  have powers (l : ℕ) (hl : N≤l) : ‖alternatingRootPowers n (m*l+1) M.roots‖ ≤ C*R^(m*l+1) := by
    let p := ringChar k
    have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
    obtain ⟨L,_,_,finite,degree⟩ := Stacks.EtaleCohomology.exists_finite_extension_finrank_eq (k:=k) p (m*l+1) (by omega)
    let := Fintype.ofFinite L
    let j : L →ₐ[k] Alg k := IsAlgClosed.lift
    rw [←degree,←tr j,degree]
    exact bound l hl L j degree
  have sharp := alternating_sum_bound n M.roots hp hc m hm N powers
  rw [tr (Algebra.ofId k (Alg k)),Module.finrank_self]
  simpa only [M.card] using sharp

end DimensionGrowth.EndpointOrthogonality
