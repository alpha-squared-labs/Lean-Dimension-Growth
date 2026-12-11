/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPolynomialPhaseExtensionTrace

/-! A geometric partition of the original scalar mask may be permuted
by arithmetic Frobenius. On a progression through degree one only its
fixed cells contribute, and each fixed cell may have its own progression. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {I : Type} [Fintype I]
variable (cell : I → Set (Vec (Alg k) n)) (σ : Equiv.Perm I)
    (disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (moves : ∀ i x, x ∈ cell i → (fun j ↦ x j ^ Fintype.card k) ∈ cell (σ i))

omit [Fintype I] in
include moves in
private theorem movePow (r : ℕ) (i : I) (x : Vec (Alg k) n) (hx : x ∈ cell i) :
    (fun j ↦ x j ^ (Fintype.card k ^ r)) ∈ cell ((σ^r) i) := by
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    simpa only [pow_succ (Fintype.card k),pow_mul,pow_succ' σ,Equiv.Perm.mul_apply] using moves _ _ ih

include disjoint moves in
/-- At degrees congruent to one modulo the permutation order the exact
sum contains only the individually Frobenius-fixed geometric cells. -/
theorem polynomialPhase_extensionSum_fixedCells (S : Set (Vec (Alg k) n)) (union : S=⋃ i,cell i)
    (P : Poly k n) (ψ : AddChar k ℂ) {L : Type} [Field L] [Fintype L] [Algebra k L]
    [FiniteDimensional k L] (j : L →ₐ[k] Alg k) (t : ℕ) (degree : Module.finrank k L=orderOf σ*t+1) :
    extensionSum (polynomialPhase S P) j ψ 0 =
      ∑ i : {i // σ i = i}, extensionSum (polynomialPhase (cell i.val) P) j ψ 0 := by
  classical
  let r := Module.finrank k L
  have acts : σ^r=σ := by
    rw [show r=orderOf σ*t+1 from degree,pow_succ,pow_mul,pow_orderOf_eq_one,one_pow,one_mul]
  have stable (x : Vec L n) (i : I) (hit : extendVec j.toRingHom x ∈ cell i) : σ i=i := by
    let y := extendVec j.toRingHom x
    have fixed : (fun a ↦ y a ^ (Fintype.card k ^ r)) = y := by
      funext a
      change j (x a) ^ (Fintype.card k ^ Module.finrank k L) = j (x a)
      rw [←Module.card_eq_pow_finrank,←map_pow,FiniteField.pow_card]
    have shift := movePow cell σ moves r i y hit
    rw [acts,fixed] at shift
    exact Classical.byContradiction (fun ne ↦ Set.disjoint_left.mp (disjoint _ _ ne) shift hit)
  simp_rw [polynomialPhase_extensionSum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hit : extendVec j.toRingHom x ∈ S
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (union ▸ hit)
    let fixed : {i // σ i=i} := ⟨i,stable x i hi⟩
    rw [ite_eq_left hit,Finset.sum_eq_single fixed,ite_eq_left hi]
    · intro b _ ne
      exact ite_eq_right fun hb ↦ Set.disjoint_left.mp
        (disjoint b.val i (fun e ↦ ne (Subtype.ext e))) hb hi
    · simp
  · have none (i : {i // σ i=i}) : extendVec j.toRingHom x ∉ cell i.val :=
      fun hc ↦ hit (union.symm ▸ Set.mem_iUnion.mpr ⟨i.val,hc⟩)
    rw [ite_eq_right hit,Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (none i))]

/-- Eventual growth of the actual extension sums of a single geometric
piece. Its defining degree, onset and prefactor may depend on the piece. -/
def PolynomialProgressionBound (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ) (R : ℝ) : Prop :=
  ∃ (m N : ℕ) (D : ℝ), 0 < m ∧ 0 ≤ D ∧ ∀ v ≥ N,
    ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L] (j : L →ₐ[k] Alg k),
      Module.finrank k L=m*v+1 → ‖extensionSum (polynomialPhase S P) j ψ 0‖ ≤ D*R^(m*v+1)

include disjoint moves in
theorem polynomialProgressionBound_of_fixedCells (S : Set (Vec (Alg k) n)) (union : S=⋃ i,cell i)
    (P : Poly k n) (ψ : AddChar k ℂ) (R : ℝ)
    (bounds : ∀ i : {i // σ i=i}, PolynomialProgressionBound (cell i.val) P ψ R) :
    PolynomialProgressionBound S P ψ R := by
  classical
  choose m N D pos nn bound using bounds
  let J := {i // σ i=i}
  let M := orderOf σ * ∏ i : J, m i
  have positive : 0<M := Nat.mul_pos (orderOf_pos σ) (Finset.prod_pos (fun i _ ↦ pos i))
  refine ⟨M,Finset.univ.sup N,∑ i : J,D i,positive,Finset.sum_nonneg (fun i _ ↦ nn i),?_⟩
  intro v after L _ _ _ _ j degree
  have eq : Module.finrank k L=orderOf σ*((∏ i : J,m i)*v)+1 := by simpa [M,Nat.mul_assoc] using degree
  rw [polynomialPhase_extensionSum_fixedCells cell σ disjoint moves S union P ψ j _ eq]
  apply (norm_sum_le ..).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨d,hd⟩ : m i ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) _
  have dpos : 0<d := Nat.pos_of_ne_zero (fun z ↦ (Nat.ne_of_gt positive) (by rw [hd,z,Nat.mul_zero]))
  have now : N i≤d*v := ((Finset.le_sup (f:=N) (Finset.mem_univ i)).trans after).trans
    (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right v dpos)
  have deg : Module.finrank k L = m i * (d*v) + 1 := by simpa only [hd,Nat.mul_assoc] using degree
  exact (bound i (d*v) now L j deg).trans_eq (by rw [←deg,degree])

end DimensionGrowth.EndpointOrthogonality
