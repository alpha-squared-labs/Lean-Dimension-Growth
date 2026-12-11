/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.GeometricWeightedPolynomialFibre
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerFrequencySupport

/-! Reduction of the original-frequency quadratic support theorem to
compact comparison on the nontrivially weighted fibres of the original
double cover. Splitting is tested only on the given constructible mask. -/

@[expose] public noncomputable section
open CategoryTheory MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Twists
variable {k : Type} [Field k] [Fintype k] {p n m b : ℕ} (T : Twists k p n m)
  (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)
  (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ)

def ordinaryPolynomialCompactModule :=
  geometricPolynomialCompactModule (T.domain z) (T.phasePolynomial z w) ⟨b,T.baseFibre_complexity size z⟩ odd ι ψ i

theorem geometricRanks_of_unit_onDomain (E : EtaleData) (one : ∀ x ∈ T.domain z, eval x (T.kummerUnitPolynomial z) = 1) :
    (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i =
      finrank Coeff (T.ordinaryPolynomialCompactModule size z w odd ι ψ i) := by
  classical
  rw [T.geometricRanks_weighted odd ι ψ i size z w E]
  unfold boundedWeightedCompactModule geometricWeightedPolynomialCompactModule
  rw [dite_eq_left one]
  rfl

omit [Fintype k] in
theorem kummerUnitPolynomial_one {F : Twists k p n m} (h : F.unit = 1) (x : Vec (Alg k) n) :
    eval x (F.kummerUnitPolynomial z) = 1 := by simp [F.kummerUnitPolynomial_eval,h,geometric]

include odd size in
theorem geometricRanks_eq_withoutKummer (E : EtaleData) (one : ∀ x ∈ T.domain z, eval x (T.kummerUnitPolynomial z) = 1) :
    (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i =
      (E.withGeometricRanks ι).rank T.withoutKummer.family ψ (Fin.append z w) i := by
  obtain ⟨_,B⟩ := kummerCover_sizes b
  exact (T.geometricRanks_of_unit_onDomain size z w odd ι ψ i E one).trans
    (T.withoutKummer.geometricRanks_of_unit_onDomain (B k p n m T size).1 z w odd ι ψ i E
      (fun x _ ↦ kummerUnitPolynomial_one z (F := T.withoutKummer) rfl x)).symm

variable (nt : ¬ ∀ x ∈ T.domain z, eval x (T.kummerUnitPolynomial z) = 1)

def weightedPermutationCompactModule :=
  let S := T.domain z
  let cx := Exists.intro b (T.baseFibre_complexity size z)
  let U := T.kummerUnitPolynomial z
  let pt := inhabited_of_nontrivialUnit S U nt
  (polynomialConstructibleModel S (T.phasePolynomial z w) cx pt).permutationCompactModule
    (polynomialConstructibleModel S U cx pt) (T.kummerUnitPolynomial_nonzero z size) odd ι ψ i

theorem geometricRanks_le_permutationCompact (E : EtaleData)
    [finitePerm : Module.Finite Coeff (T.weightedPermutationCompactModule size z w odd ι ψ i nt)] :
    (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i ≤
      finrank Coeff (T.weightedPermutationCompactModule size z w odd ι ψ i nt) := by
  classical
  rw [T.geometricRanks_weighted odd ι ψ i size z w E]
  unfold boundedWeightedCompactModule geometricWeightedPolynomialCompactModule
  rw [dite_eq_right nt]
  unfold weightedPermutationCompactModule
  let cx := Exists.intro b (T.baseFibre_complexity size z)
  let pt := inhabited_of_nontrivialUnit _ _ nt
  let : Module.Finite Coeff ((polynomialConstructibleModel (T.domain z) (T.phasePolynomial z w) cx pt).permutationCompactModule
    (polynomialConstructibleModel (T.domain z) (T.kummerUnitPolynomial z) cx pt) (T.kummerUnitPolynomial_nonzero z size) odd ι ψ i) := finitePerm
  exact (polynomialConstructibleModel (T.domain z) (T.phasePolynomial z w) cx pt).signCompact_finrank_le
    (polynomialConstructibleModel (T.domain z) (T.kummerUnitPolynomial z) cx pt) (T.kummerUnitPolynomial_nonzero z size) odd ι ψ i

end Twists

/-- Finite dimensionality and compact Shapiro on the top permutation module,
compared with the ordinary module on the same geometric double cover. -/
def KummerTopCompactComparison (ι : Coeff →+* ℂ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (p n m b c : ℕ) (T : Twists k p n m)
    (size : T.size b) (coverSize : T.kummerCover.size c), T.finiteFibres → ∀ (z : Vec (Alg k) p) (e : ℕ),
    0 < e → affineDim (T.domain z) = e →
    (∀ C, topComponent (T.domain z) C e → e < finrank (Alg k) (outputDirections (T.D z) C)) → ∀ (nt : ¬ ∀ x ∈ T.domain z, eval x (T.kummerUnitPolynomial z) = 1)
      (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ w,
    let M := T.weightedPermutationCompactModule size z w odd ι ψ (2*e) nt
    Module.Finite Coeff M ∧ Nonempty (M ≅ T.kummerCover.ordinaryPolynomialCompactModule coverSize z w odd ι ψ (2*e))

theorem geometricRanks_kummerTopAlternatives (E : EtaleData) (ι : Coeff →+* ℂ)
    (comparison : KummerTopCompactComparison ι) : KummerTopSupportAlternatives (E.withGeometricRanks ι) := by
  intro k _ _ p n m T ψ odd add ⟨b,size⟩ finite z e pos dim wide
  classical
  by_cases one : ∀ x ∈ T.domain z, eval x (T.kummerUnitPolynomial z) = 1
  · exact Or.inl fun w hw ↦ fun h ↦ hw ((T.geometricRanks_eq_withoutKummer size z w odd ι ψ (2*e) E one).trans h)
  · refine Or.inr fun w hw ↦ ?_
    obtain ⟨c,good⟩ := Twists.kummerCover_sizes b
    let coverSize := (good k p n m T size).2
    obtain ⟨fin,iso⟩ := comparison k p n m b c T size coverSize finite z e pos dim wide one odd ψ add w
    have le := T.geometricRanks_le_permutationCompact size z w odd ι ψ (2*e) one E
    have equal := iso.some.toLinearEquiv.finrank_eq.trans
      (T.kummerCover.geometricRanks_of_unit_onDomain coverSize z w odd ι ψ (2*e) E
        (fun x _ ↦ Twists.kummerUnitPolynomial_one z (F := T.kummerCover) rfl x)).symm
    exact Nat.ne_of_gt ((Nat.pos_of_ne_zero hw).trans_le (le.trans_eq equal))

end DimensionGrowth
