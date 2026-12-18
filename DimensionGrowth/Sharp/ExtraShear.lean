/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import Mathlib.Tactic

/-! If the first row is allowed the second row's width, it can be
multiplied by a nonzero integer independently of the shears. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SharpSeven

theorem expand (K : Type) [Field K] [NumberField K] :
    ∃ A ≥ (1:ℝ), ∀ (z : Fin 3 → Vec K 9) (L : Fin 3 → ℝ),
      1 ≤ L 0 → Monotone L → LinearIndependent K z →
      (∀ i, z i ∈ integralBox K 9 (L i)) →
      ∃ E : Finset (Fin 3 → Vec K 9), (∏ i, L i)/L 0^3*(L 1/L 0) ≤ E.card ∧
        ∀ w ∈ E, LinearIndependent K w ∧ Submodule.span K (Set.range w) =
          Submodule.span K (Set.range z) ∧
          ∀ i, w i ∈ integralBox K 9 (A*L (max 1 i)) := by
  classical
  obtain ⟨c,hc,shear⟩ := integralShearMultiplicity K
  obtain ⟨q,hq,scalars⟩ := integralScalars_lower K
  let A := max c (2*q)
  refine ⟨A,hc.trans (le_max_left ..),?_⟩
  intro z L unit order li box
  have pos (i) := zero_lt_one.trans_le (unit.trans (order (Fin.zero_le i)))
  obtain ⟨F,big,valid⟩ := shear 2 9 z L unit (fun i ↦ order (Fin.zero_le i)) li box
  have ratio := (one_le_div (pos 0)).mpr (order (by decide : (0:Fin 3) ≤ 1))
  obtain ⟨T,many,width⟩ := scalars (2*(L 1/L 0)) (by linarith)
  have count : L 1/L 0 ≤ ((T.erase 0).card:ℝ) := by
    have h : T.card ≤ (T.erase 0).card+1 := by
      by_cases t : 0 ∈ T
      · rw [Finset.card_erase_add_one t]
      · simp [Finset.erase_eq_of_notMem t]
    linarith [show (T.card:ℝ) ≤ (T.erase 0).card+1 by exact_mod_cast h]
  have first (w) (hw : w ∈ F) : w 0 = z 0 := by
    obtain ⟨t,_,rfl⟩ := (valid w hw).1
    simp
  let f (p : (Fin 3 → Vec K 9) × K) := Function.update p.1 (0:Fin 3) (p.2 • z 0)
  let V := F ×ˢ T.erase 0
  have inj : Set.InjOn f (V : Set _) := by
    rintro ⟨w,t⟩ hw ⟨v,s⟩ hv eq
    apply Prod.ext
    · funext i
      by_cases hi : i = 0
      · subst i
        exact (first w (Finset.mem_product.mp hw).1).trans (first v (Finset.mem_product.mp hv).1).symm
      · simpa [f,hi] using congrFun eq i
    · apply smul_left_injective K (li.ne_zero 0)
      simpa [f] using congrFun eq 0
  refine ⟨V.image f,?_,?_⟩
  · rw [Finset.card_image_of_injOn inj,Finset.card_product,Nat.cast_mul]
    exact mul_le_mul big count (by linarith) (Nat.cast_nonneg _)
  intro v hv
  obtain ⟨⟨w,t⟩,hw,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨mem,ht⟩ := Finset.mem_product.mp hw
  obtain ⟨nz,tmem⟩ := Finset.mem_erase.mp ht
  obtain ⟨_,ind,same,bnd⟩ := valid w mem
  let u (i : Fin 3) : Kˣ := if i = 0 then Units.mk0 t nz else 1
  have eq : f (w,t) = u • w := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [f,u,first w mem]
    · simp [f,u,hi]
  have free : LinearIndependent K (f (w,t)) := eq.symm ▸ ind.units_smul u
  refine ⟨free,Submodule.eq_of_le_of_finrank_eq ?_ ?_,?_⟩
  · rw [←same,eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Submodule.span K (Set.range w)).smul_mem (u i : K) (Submodule.subset_span (Set.mem_range_self i))
  · rw [finrank_span_eq_card free,finrank_span_eq_card li]
  · intro i
    by_cases hi : i = 0
    · subst i
      have tw := width t tmem
      simp only [f,Function.update_self,max_eq_left (by decide : (0:Fin 3) ≤ 1)]
      refine ⟨fun j ↦ tw.1.mul ((box 0).1 j),?_⟩
      intro j v
      rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_pow]
      have p := pos 0
      have qp := zero_lt_one.trans_le hq
      exact (mul_le_mul (tw.2 v) ((box 0).2 j v) (pow_nonneg (apply_nonneg ..) _)
        (by positivity)).trans (calc
          _ = (2*q)*L 1 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (pos 1).le)
    · simp only [f,Function.update_of_ne hi]
      exact ⟨(bnd i).1,fun j v ↦ ((bnd i).2 j v).trans
        (mul_le_mul (le_max_left ..) (order (le_max_right ..)) (pos i).le
          ((zero_le_one.trans hc).trans (le_max_left ..)))⟩

end DimensionGrowth.SharpSeven
