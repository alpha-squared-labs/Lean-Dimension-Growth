/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryMixedKloosterman
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanPolynomialCover
public import DimensionGrowth.Statements.Sources
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
import Mathlib.Tactic

/-! The curve trace calculation for the mixed Kloosterman sum. The open
curve omits the distinct geometric zeros and infinity. Only rational
zeros contribute when the summation domain is completed. -/

public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

@[expose] def kloostermanInfinity (k : Type) [Field k] : Point k 2 :=
  Projectivization.mk k ![1,0] (fun h ↦ one_ne_zero (congrFun h 0))

@[expose] def kloostermanPunctures (P : Polynomial k) : Finset (Point (Alg k) 2) :=
  insert (kloostermanInfinity (Alg k)) (((P.map (algebraMap k (Alg k))).roots.toFinset).image
    fun x ↦ Projectivization.mk (Alg k) ![x,1] (fun h ↦ one_ne_zero (congrFun h 1)))

theorem kloostermanPunctures_card (P : Polynomial k) :
    (kloostermanPunctures P).card ≤ P.natDegree + 1 := by
  apply (Finset.card_insert_le ..).trans
  apply Nat.add_le_add_right
  exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots_map_le_natDegree P))

/-- GOS on the punctured projective line. The finite points can have
arbitrary root multiplicity. Only the Swan conductor at infinity enters
the compactly supported first Betti number. -/
theorem mixedKloosterman_curveRank [Fintype k] (H : EtaleData) (P : Polynomial k)
    (L : H.curveSystem k (kloostermanPunctures P)) (m : ℕ)
    (gos : (H.curveCompactRank L 0 : ℤ) - H.curveCompactRank L 1 + H.curveCompactRank L 2 =
      (H.curveRank L : ℤ) * (2 - (kloostermanPunctures P).card) - ∑ x, (H.swan L x : ℤ))
    (rank : H.curveRank L = 2) (h₀ : H.curveCompactRank L 0 = 0)
    (h₂ : H.curveCompactRank L 2 = 0)
    (tame : ∀ x : kloostermanPunctures P, x.val ≠ kloostermanInfinity (Alg k) → H.swan L x = 0)
    (wild : ∀ x : kloostermanPunctures P, x.val = kloostermanInfinity (Alg k) →
      H.swan L x ≤ P.natDegree + 2 * m) :
    H.curveCompactRank L 1 + 2 ≤ 3 * P.natDegree + 2 * m := by
  let infPt : kloostermanPunctures P := ⟨kloostermanInfinity _, Finset.mem_insert_self ..⟩
  have only_inf : (∑ x : kloostermanPunctures P, (H.swan L x : ℤ)) = H.swan L infPt := by
    apply Finset.sum_eq_single_of_mem infPt (Finset.mem_univ _)
    intro x _ ne
    rw [tame x (fun eq ↦ ne (Subtype.ext eq)), Nat.cast_zero]
  rw [only_inf, rank, h₀, h₂] at gos
  have size := kloostermanPunctures_card P
  have infinity := wild infPt rfl
  omega

/-- Filling in the omitted rational roots changes the complete mixed
sum by at most the number of distinct rational roots, even for an
inseparable polynomial with repeated roots. -/
theorem mixedKloosterman_rootError [Fintype k] (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (P R : Polynomial k) (nonzero : P ≠ 0) :
    let term (x : k) := ψ (R.eval x) * kloostermanSum ψ 1 (P.eval x)
    ‖(∑ x, term x) - ∑ x ∈ univ.filter (fun y ↦ P.eval y ≠ 0), term x‖ ≤
      (P.roots.toFinset.card : ℝ) := by
  intro term
  let roots := P.roots.toFinset
  have mem (x : k) : x ∈ roots ↔ P.eval x = 0 := by
    simp [roots, Polynomial.mem_roots nonzero, Polynomial.IsRoot]
  have filter : univ.filter (fun y ↦ P.eval y = 0) = roots := by ext x; simp [mem]
  have split := Finset.sum_filter_add_sum_filter_not univ (fun x ↦ P.eval x = 0) term
  rw [filter, add_comm] at split
  rw [← split, add_sub_cancel_left]
  calc
    _ ≤ ∑ x ∈ roots, ‖term x‖ := norm_sum_le ..
    _ = ∑ _x ∈ roots, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [term, (mem x).mp hx, kloosterman_zero ψ nt]
    _ = roots.card := by simp

/-- A trace comparison on the open curve and the weight-two bound on
its first compact cohomology imply the uniform numerical bound for the
original finite-field sum. The multiset counts Frobenius eigenvalues
with algebraic multiplicities. -/
theorem mixedKloosterman_of_curveTrace [Fintype k] (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (P R : Polynomial k) (degree : P.natDegree = 4 ∨ P.natDegree = 6) (twist : R.natDegree ≤ 3)
    (α : Multiset ℂ) (budget : α.card + 2 ≤ 3 * P.natDegree + 2 * R.natDegree)
    (trace : ∑ x ∈ univ.filter (fun y ↦ P.eval y ≠ 0), ψ (R.eval x) * kloostermanSum ψ 1 (P.eval x) = α.sum)
    (weight : ∀ z ∈ α, ‖z‖ ≤ residueSize k) :
    ‖∑ x, ψ (R.eval x) * kloostermanSum ψ 1 (P.eval x)‖ ≤ 22 * residueSize k + P.natDegree := by
  have nonzero : P ≠ 0 := by rintro rfl; simp at degree
  have error := mixedKloosterman_rootError ψ nt P R nonzero
  dsimp only at error
  rw [trace] at error
  have rank : α.card ≤ 22 := by omega
  have openBound : ‖α.sum‖ ≤ 22 * residueSize k := by
    apply (norm_multiset_sum_le α).trans
    have e := Multiset.sum_le_card_nsmul (α.map norm) (residueSize k) (fun y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
      exact weight z hz)
    rw [Multiset.card_map, nsmul_eq_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast rank) (Nat.cast_nonneg _))
  let S := ∑ x, ψ (R.eval x) * kloostermanSum ψ 1 (P.eval x)
  have tri := norm_add_le (S - α.sum) α.sum
  rw [sub_add_cancel] at tri
  have roots : P.roots.toFinset.card ≤ P.natDegree := (Multiset.toFinset_card_le _).trans P.card_roots'
  exact tri.trans ((add_le_add (error.trans (by exact_mod_cast roots)) openBound).trans_eq (add_comm ..))

open KloostermanPolynomialCover in
/-- The published curve argument, conditional on its geometric comparison statements. All
cohomology ranks and all Frobenius eigenvalues here belong to the same sheaf on the same punctured
line. The generic restriction is the actual one induced by t=P(x).

For the Kloosterman sheaf, see N. M. Katz, *Gauss sums, Kloosterman sums, and monodromy groups*
(1988), Theorem 4.1.1, Corollary 4.1.2 and §7.4.1. For the compact weight bound, see P. Deligne,
*La conjecture de Weil. II* (1980), Corollary 3.3.4. -/
theorem mixedKloosterman_curveComparison [Fintype k] (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (P R : Polynomial k) (degree : P.natDegree = 4 ∨ P.natDegree = 6) (twistDeg : R.natDegree ≤ 3)
    (hp : (P.map (algebraMap k (Alg k))).derivative ≠ 0)
    {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (ρ : Representation K (TargetGroup (Alg k)) V) [ρ.IsIrreducible]
    (u : TargetGroup (Alg k)) (nontrivial : ρ u ≠ 1) (square : (ρ u - 1) ^ 2 = 0)
    (χ : SourceGroup _ hp →* Kˣ) (τ : Representation K (SourceGroup _ hp) V)
    (twist : ∀ g v, τ g v = (χ g : K) • ρ (pullback _ hp g) v)
    (H : EtaleData) (L : H.curveSystem k (kloostermanPunctures P)) (rank : H.curveRank L = 2)
    (h₀ : H.curveCompactRank L 0 = 0) (duality : H.curveCompactRank L 2 = Module.finrank K τ.Coinvariants)
    (gos : (H.curveCompactRank L 0 : ℤ) - H.curveCompactRank L 1 + H.curveCompactRank L 2 =
      (H.curveRank L : ℤ) * (2 - (kloostermanPunctures P).card) - ∑ x, (H.swan L x : ℤ))
    (tame : ∀ x : kloostermanPunctures P, x.val ≠ kloostermanInfinity (Alg k) → H.swan L x = 0)
    (wild : ∀ x : kloostermanPunctures P, x.val = kloostermanInfinity (Alg k) →
      H.swan L x ≤ P.natDegree + 2 * R.natDegree)
    (localTrace : k → ℂ) (stalk : ∀ x, P.eval x ≠ 0 →
      localTrace x = -(ψ (R.eval x) * kloostermanSum ψ 1 (P.eval x)))
    (α : Fin 3 → Multiset ℂ) (dimensions : ∀ i, (α i).card = H.curveCompactRank L i.val)
    (trace : ∑ x ∈ univ.filter (fun y ↦ P.eval y ≠ 0), localTrace x =
      (α 0).sum - (α 1).sum + (α 2).sum)
    (weight : ∀ z ∈ α 1, ‖z‖ ≤ residueSize k) :
    ‖∑ x, ψ (R.eval x) * kloostermanSum ψ 1 (P.eval x)‖ ≤ 22 * residueSize k + P.natDegree := by
  have := twisted_coinvariants _ hp ρ u nontrivial square χ τ twist
  have h₂ : H.curveCompactRank L 2 = 0 := duality.trans (Module.finrank_eq_zero_of_subsingleton ..)
  have low : α 0 = 0 := Multiset.card_eq_zero.mp ((dimensions 0).trans h₀)
  have high : α 2 = 0 := Multiset.card_eq_zero.mp ((dimensions 2).trans h₂)
  apply mixedKloosterman_of_curveTrace ψ nt P R degree twistDeg (α 1) _ _ weight
  · rw [dimensions]
    exact mixedKloosterman_curveRank H P L _ gos rank h₀ h₂ tame wild
  · simp only [low, high, Multiset.sum_zero, zero_sub, add_zero] at trace
    apply neg_injective
    rw [← trace, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ (stalk x (Finset.mem_filter.mp hx).2).symm

end DimensionGrowth
