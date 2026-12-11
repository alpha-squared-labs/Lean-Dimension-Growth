/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveBlockHomSpectra

/-! At a closed point the weight filter retains exactly the blocks indexed
by that weight. Their ordered Hom traces give the pointwise End trace. -/
public noncomputable section
open Polynomial Matrix Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem rootsProduct {T : Type*} (J : Finset T) (P : T → Polynomial ℂ) (nz : ∀ t, P t ≠ 0) :
    (∏ t ∈ J, P t).roots = ∑ t ∈ J, (P t).roots := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    rw [Finset.prod_insert ht,Finset.sum_insert ht,Polynomial.roots_mul (mul_ne_zero (nz t)
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ nz v)),ih]

/-- Filtering a factorization of the original polynomial selects the complete
root multisets of the blocks of weight i, with their multiplicities. -/
theorem filteredBlockRoots {T : Type*} [Fintype T] (P : T → Polynomial ℂ) (nz : ∀ t, P t ≠ 0)
    (β : T → ℤ) (i : ℤ) {q : ℝ} (hq : 1 < q) {d : ℕ} (hd : 0 < d)
    (abs : ∀ t z, (P t).IsRoot z → ‖z‖ = (q^((β t:ℝ)/2))^d) :
    (∏ t, P t).roots.filter (fun z ↦ ‖z‖ = (q^((i:ℝ)/2))^d) =
      ∑ t : ↥(Finset.univ.filter (fun t ↦ β t = i)), (P t.val).roots := by
  let J := Finset.univ.filter fun t ↦ β t = i
  have sel (t : T) (z : ℂ) (hz : z ∈ (P t).roots) : ‖z‖ = (q^((i:ℝ)/2))^d ↔ β t = i := by
    rw [abs t z (Polynomial.isRoot_of_mem_roots hz)]
    constructor
    · intro h
      have eq := (pow_left_inj₀ (Real.rpow_nonneg (zero_le_one.trans hq.le) _)
        (Real.rpow_nonneg (zero_le_one.trans hq.le) _) hd.ne').mp h
      have ex := (Real.strictMono_rpow_of_base_gt_one hq).injective eq
      exact_mod_cast (by linarith : (β t:ℝ) = i)
    · rintro eq
      rw [eq]
  rw [roots_filter_pureFactors Finset.univ P nz _ _ sel,rootsProduct _ P nz]
  exact (Finset.sum_coe_sort J _).symm

private theorem powerSum_overBlocks {T : Type*} (J : Finset T) (Z : T → Multiset ℂ) (f : ℂ → ℂ) :
    ((∑ t ∈ J, Z t).map f).sum = ∑ t ∈ J, ((Z t).map f).sum := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert t s ht ih => simp only [Finset.sum_insert ht,Multiset.map_add,Multiset.sum_add,ih]

private theorem homTrace (E : Type*) [Field E] {G : Type*} [Group G]
    {a b : ℕ} (ρ : G →* GL (Fin a) E) (τ : G →* GL (Fin b) E) (θ : E →+* ℂ) (g : G) (m : ℕ) :
    θ ((((kroneckerRepresentation (contragredient ρ) τ) g).val ^ m).trace) =
      (((ρ g).val.charpoly.map θ).roots.map (fun z ↦ z⁻¹^m)).sum *
        (((τ g).val.charpoly.map θ).roots.map (·^m)).sum := by
  rw [← Units.val_pow_eq_pow_val,← map_pow,trace_kroneckerRepresentation,contragredient_val,
    Matrix.trace_transpose,map_pow,← inv_pow,Units.val_pow_eq_pow_val,Matrix.coe_units_inv,
    map_pow τ g m,Units.val_pow_eq_pow_val,map_mul,map_trace_inv_pow θ (ρ g).isUnit m,map_trace_pow_eq_sum_roots θ (τ g).val m]

/-- The power moment for the selected roots is the sum of the actual
matrix power traces of the ordered pairs of selected pure blocks. -/
theorem selectedBlock_endPowerTrace {E G T : Type*} [Field E] [Group G] [Fintype T]
    (r : T → ℕ) (σ : (t : T) → G →* GL (Fin (r t)) E) (θ : E →+* ℂ) (g : G)
    (L : Multiset ℂ) (roots : L = ∑ t, ((σ t g).val.charpoly.map θ).roots) (m : ℕ) :
    (L.map (·^m)).sum * (L.map (fun z ↦ z⁻¹^m)).sum =
      ∑ t : T × T, θ (((kroneckerRepresentation (contragredient (σ t.1)) (σ t.2) g).val ^ m).trace) := by
  rw [roots,powerSum_overBlocks,powerSum_overBlocks,mul_comm,Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ (homTrace E (σ a) (σ b) θ g m).symm

end DimensionGrowth
