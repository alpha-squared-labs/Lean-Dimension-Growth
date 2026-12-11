/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.LinearAlgebra.Trace

/-! An integral Lefschetz trace of a prime-order deck generator determines
the multiplicities of all its nontrivial characters, even over a field of
characteristic zero in which the cyclotomic polynomial splits. -/
public noncomputable section
open Module
namespace DimensionGrowth.Fourier

variable {K : Type*} [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]
    {ζ : K} (prim : IsPrimitiveRoot ζ p)

include prim

/-- Signed multiplicities are allowed, so the assertion also applies to an
alternating cohomology trace. -/
theorem primeDeckMultiplicities_of_rationalTrace (a : Fin p → ℚ) (t : ℚ)
    (trace : ∑ i, (a i : K) * ζ ^ i.val = t) :
    ∀ i j : Fin p, i ≠ 0 → j ≠ 0 → a i = a j := by
  classical
  let c (i : Fin p) : ℚ := a i - if i = 0 then t else 0
  have vanish : ∑ i, (c i : K) * ζ ^ i.val = 0 := by
    simp only [c,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib,trace]
    simp [apply_ite,ite_mul]
  intro i j hi hj
  have h := (prim.sum_eq_zero_iff_forall_eq hp.out c).mp vanish i j
  simpa [c,hi,hj] using h

/-- A concrete eigenspace then has its first rank fixed by the total rank
and the multiplicity of the invariant character. -/
theorem primeDeckRankBalance (m : Fin p → ℕ) (t : ℚ)
    (trace : ∑ i, (m i : K) * ζ ^ i.val = t) (j : Fin p) (nontrivial : j ≠ 0) :
    ∑ i, m i = m 0 + (p-1) * m j := by
  classical
  have h (i : Fin p) (hi : i ≠ 0) : m i = m j := by
    have h := primeDeckMultiplicities_of_rationalTrace prim (fun i ↦ (m i : ℚ)) t
      (by simpa using trace) i j hi nontrivial
    exact_mod_cast h
  rw [←Finset.add_sum_erase (Finset.univ : Finset (Fin p)) m (Finset.mem_univ 0)]
  congr 1
  rw [Finset.sum_congr rfl (g:=fun _ ↦ m j) (fun i hi ↦ h i (Finset.ne_of_mem_erase hi)),
    Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,smul_eq_mul]

variable {V ι : Type*} [AddCommGroup V] [Module K V] [Fintype ι]
/-- The multiplicity statement on an actual finite-dimensional endomorphism
with the eigenbasis of a cyclic deck action. -/
theorem primeDeckEigenbasisRank (T : V →ₗ[K] V) (b : Basis ι K V) (wt : ι → Fin p)
    (eigen : ∀ i, T (b i) = ζ^(wt i).val • b i) (t : ℚ) (trace : LinearMap.trace K V T = t)
    (j : Fin p) (nontrivial : j ≠ 0) :
    Fintype.card ι = Nat.card {i // wt i = 0} + (p-1) * Nat.card {i // wt i = j} := by
  classical
  let m (i : Fin p) := (Finset.univ.filter (fun x ↦ wt x = i)).card
  have raw : ∑ x, ζ ^ (wt x).val = (t : K) := by
    simpa [LinearMap.trace_eq_matrix_trace K b,Matrix.trace,LinearMap.toMatrix_apply,eigen] using trace
  have ph : ∑ i, (m i : K) * ζ^i.val = t := by
    rw [←raw]
    calc
      _ = ∑ i, ∑ x ∈ Finset.univ.filter (fun x ↦ wt x = i), ζ ^ (wt x).val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_congr rfl (g:=fun _ ↦ ζ^i.val) (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2])]
        simp [m]
      _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  have total : ∑ i, m i = Fintype.card ι := by
    exact (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ) (f:=wt)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have h := primeDeckRankBalance prim m t ph j nontrivial
  simpa only [total, m,Nat.card_eq_fintype_card,Fintype.card_subtype] using h

end DimensionGrowth.Fourier
