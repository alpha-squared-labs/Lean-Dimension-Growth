/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticePacking
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

/-! Growth of integral balls by reduction modulo an integer. -/
@[expose] public noncomputable section
open NumberField Module
namespace DimensionGrowth.SharpNear

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def ball (U : Submodule K (Vec K n)) (R : ℝ) : Set (Vec K n) :=
  {x | x ∈ U ∧ (∀ i, IsIntegral ℤ (x i)) ∧ ∀ i (v : InfinitePlace K), v (x i) ≤ R}

theorem ballFinite (U : Submodule K (Vec K n)) {R : ℝ} (_hr : 0 ≤ R) : (ball U R).Finite := by
  have small := translatedBox_minima U 0 (max 1 (R^finrank ℚ K)) (le_max_left ..)
  exact small.1.subset fun x hx ↦ ⟨show x-0 ∈ U by simpa using hx.1,hx.2.1,
    fun i v ↦ (pow_le_pow_left₀ (apply_nonneg ..) (hx.2.2 i v) _).trans (le_max_right ..)⟩

theorem ballGrowth (U : Submodule K (Vec K n)) {B R : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ R)
    (N : ℕ) (hn : 0 < N) (large : 2*B ≤ N*R) :
    (ball U B).ncard ≤ N^(finrank ℚ K * finrank K U)*(ball U R).ncard := by
  classical
  let L := integralSubspace U
  let D := (nsmulAddMonoidHom (α := L) N).range
  have rankBound : Nat.card (L ⧸ D) ≤ N^(finrank ℚ K * finrank K U) := by
    change D.index ≤ _
    rw [show D.index = N^finrank ℤ L from AddSubgroup.index_range_nsmul L N]
    exact Nat.pow_le_pow_right hn (integralSubspace_rank_le U)
  have finite : Finite (L ⧸ D) := Nat.finite_of_card_ne_zero (by
    change D.index ≠ 0
    rw [show D.index = N^finrank ℤ L from AddSubgroup.index_range_nsmul L N]
    positivity)
  let S := ball U B
  let T := ball U R
  let := Fintype.ofFinite (L ⧸ D)
  let := (ballFinite U hb).fintype
  let := (ballFinite U hr).fintype
  let lift (x : S) : L := ⟨fun i ↦ ⟨x.val i,x.property.2.1 i⟩,x.property.1⟩
  let key (x : S) : L ⧸ D := QuotientAddGroup.mk (lift x)
  have fibre (q : L ⧸ D) : Fintype.card {x // key x = q} ≤ Fintype.card T := by
    let I := {x // key x = q}
    cases isEmpty_or_nonempty I with
    | inl empty => exact (Fintype.card_eq_zero (α := I)).le.trans (Nat.zero_le _)
    | inr ne =>
      let b : I := ne.some
      have pre (i : I) : ∃ y : L, N • y = lift i.val-lift b.val :=
        QuotientAddGroup.eq_iff_sub_mem.mp (i.property.trans b.property.symm)
      choose y hy using pre
      let f (i : I) (k : Fin n) := ((y i).val k : K)
      have eq (i : I) (k : Fin n) :
          (N:K)*f i k = i.val.val k-b.val.val k := by
        have t := congrFun (congrArg Subtype.val (hy i)) k
        change N • (y i).val k = (lift i.val).val k-(lift b.val).val k at t
        have e := congrArg (algebraMap (𝓞 K) K) t
        rw [nsmul_eq_mul,map_mul,map_natCast,map_sub] at e
        exact e
      have mem (i : I) : f i ∈ T := by
        refine ⟨(y i).property,fun k ↦ ((y i).val k).property,?_⟩
        intro k v
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
        rw [←v.map_natCast N,←map_mul,eq,v.map_natCast]
        exact (v.val.sub_le_add _ _).trans (by
          exact (add_le_add (i.val.property.2.2 k v) (b.val.property.2.2 k v)).trans (by linarith))
      apply Fintype.card_le_of_injective (fun i ↦ (⟨f i,mem i⟩ : T))
      intro i j e
      apply Subtype.ext
      apply Subtype.ext
      funext k
      have eqf : f i = f j := congrArg Subtype.val e
      exact sub_left_inj.mp (by rw [←eq i k,←eq j k,eqf] :
        i.val.val k-b.val.val k = j.val.val k-b.val.val k)
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  calc
    Fintype.card S = ∑ q : L ⧸ D, Fintype.card {i // key i = q} := by
      simpa only [Fintype.card_sigma] using (Fintype.card_congr (Equiv.sigmaFiberEquiv key)).symm
    _ ≤ ∑ _q : L ⧸ D, Fintype.card T := Finset.sum_le_sum fun q _ ↦ fibre q
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simpa only [Nat.card_eq_fintype_card,Nat.cast_id] using rankBound)

end DimensionGrowth.SharpNear
