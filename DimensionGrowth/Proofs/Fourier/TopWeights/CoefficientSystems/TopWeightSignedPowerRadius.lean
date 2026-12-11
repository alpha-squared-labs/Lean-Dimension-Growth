/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalPowerSums
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalitySignedProgressionTrace

/-! In the highest surviving cohomological degree, an eigenvalue of
maximal weight cannot cancel with a lower degree in the signed power sums. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
open Deligne
set_option autoImplicit false

/-- Growth of the alternating power traces bounds every root isolated in
one degree, with arbitrary positive multiplicity. -/
theorem alternatingRootPowers_isolatedRadius (d i : ℕ) (hi : i ≤ 2*d) (s : ℕ → Multiset ℂ)
    (α : ℂ) (mem : α ∈ s i) (isolated : ∀ j ≤ 2*d, α ∈ s j → j = i)
    {C R : ℝ} (pos : 0 < R) (nonneg : 0 ≤ C) (N : ℕ)
    (bd : ∀ m ≥ N, ‖alternatingRootPowers d m s‖ ≤ C*R^m) : ‖α‖ ≤ R := by
  classical
  let J := (j : Fin (2*d+1)) × (s j : Type)
  let a (u : J) : ℂ := u.2
  let c (u : J) : ℂ := (-1:ℂ)^u.1.val
  have eq (m : ℕ) : (∑ u : J, c u * a u^m) = alternatingRootPowers d m s := by
    change (∑ u : (j : Fin (2*d+1)) × (s j : Type), _) = _
    rw [Fintype.sum_sigma,alternatingRootPowers,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ x : s j.val, (-1:ℂ)^j.val * (x:ℂ)^m) = _
    rw [← Finset.mul_sum,Finset.sum_eq_multiset_sum]
    exact congrArg ((-1:ℂ)^j.val*·) (congrArg Multiset.sum (Multiset.map_univ (s j.val) (·^m)))
  by_contra! large
  let T := Finset.univ.filter fun u : J ↦ a u = α
  have zero : ∑ u ∈ T, c u = 0 :=
    EndpointOrthogonality.highPowerCoefficient_cancel a c pos nonneg N (fun m hm ↦ (eq m).symm ▸ bd m hm) α large
  have same (u : J) (h : u ∈ T) : c u = (-1:ℂ)^i := by
    have ha := (Finset.mem_filter.mp h).2
    have root : a u ∈ s u.1.val := Multiset.count_pos.mp (Nat.zero_lt_of_lt u.2.2.isLt)
    rw [ha] at root
    exact congrArg ((-1:ℂ)^·) (isolated u.1.val (by have := u.1.isLt; omega) root)
  have found : ∃ v : s i, (v:ℂ) = α := ⟨(s i).mkToType α ⟨0,Multiset.count_pos.mpr mem⟩,rfl⟩
  obtain ⟨v,hv⟩ := found
  have npos : 0 < T.card := Finset.card_pos.mpr ⟨⟨⟨i,by omega⟩,v⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul] at zero
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr npos.ne') (pow_ne_zero i (by norm_num))) zero

end DimensionGrowth
