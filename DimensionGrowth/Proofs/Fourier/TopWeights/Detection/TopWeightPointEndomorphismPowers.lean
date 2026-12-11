/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightTrace
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightEigenvalues

/-! Power compatibility of the trace on the full endomorphism algebra
of a pure weight part. Multiplicities label distinct pairs of roots. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
set_option autoImplicit false

/-- Filtering by a fixed weight commutes with passing to any positive
residue degree, with algebraic multiplicities on both sides. -/
theorem topWeightRoots_filter_pow (s : Multiset ℂ) {q : ℝ} (hq : 0 < q) (w : ℝ) (m : ℕ) (hm : 0 < m) :
    ((s.map (·^m)).filter (fun x ↦ ‖x‖ = (q^m)^w)) =
      (s.filter (fun x ↦ ‖x‖ = q^w)).map (·^m) := by
  rw [Multiset.filter_map]
  apply congrArg (Multiset.map (·^m))
  apply Multiset.filter_congr
  intro x _
  change ‖x^m‖ = (q^m)^w ↔ _
  rw [norm_pow,← Real.rpow_pow_comm hq.le]
  exact pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg hq.le _) hm.ne'

/-- Above a single arithmetic point the End spectrum consists entirely of
unit roots, namely all pairwise quotients of the weight-i roots. -/
theorem topWeightEndTrace_residuePowers (s : Multiset ℂ) {q : ℝ} (hq : 0 < q) (i : ℕ)
    (nonempty : 0 < (s.filter (fun x ↦ ‖x‖ = q^((i:ℝ)/2))).card) :
    ∃ (u : ℕ) (v : Fin (u+1) → Circle), ∀ m : ℕ, 0 < m →
      topWeightEndTrace (q^m) i (s.map (·^m)) = ∑ t, (v t : ℂ)^m := by
  classical
  let L := s.filter (fun x ↦ ‖x‖ = q^((i:ℝ)/2))
  have member (x : L) : (x:ℂ) ∈ L := Multiset.count_pos.mp (Nat.zero_lt_of_lt x.2.isLt)
  have absval (x : L) : ‖(x:ℂ)‖ = q^((i:ℝ)/2) := (Multiset.mem_filter.mp (member x)).2
  let V := L.ToType × L.ToType
  have : Nonempty (L : Type) := Fintype.card_pos_iff.mp (by simpa only [Multiset.card_coe] using nonempty)
  obtain ⟨u,card⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=V)).ne'
  let e : Fin (u+1) ≃ V := (Fintype.equivFinOfCardEq card).symm
  let unit (t : V) : Circle := ⟨(t.1:ℂ) / (t.2:ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,absval,absval,div_self (Real.rpow_pos_of_pos hq _).ne'])⟩
  refine ⟨u,unit ∘ e,fun m hm ↦ ?_⟩
  have enum (f : ℂ → ℂ) : (L.map f).sum = ∑ x : L, f x := by
    rw [Finset.sum_eq_multiset_sum,← Multiset.map_univ L f]
  unfold topWeightEndTrace
  rw [topWeightRoots_filter_pow s hq _ m hm]
  change (L.map (·^m)).sum * (((L.map (·^m)).map (fun α ↦ α⁻¹)).sum) = ∑ t, ((unit (e t):Circle):ℂ)^m
  rw [Multiset.map_map,enum,enum,Equiv.sum_comp e (fun t ↦ (unit t:ℂ)^m)]
  change _ = ∑ t : L.ToType × L.ToType, (((t.1:ℂ)/(t.2:ℂ))^m)
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  simp only [Function.comp_apply,div_pow]
  simp only [div_eq_mul_inv]

end DimensionGrowth
