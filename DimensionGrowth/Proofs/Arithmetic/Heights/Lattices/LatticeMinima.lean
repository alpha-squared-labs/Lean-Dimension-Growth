/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Localization.Module

/-! The relative successive minima of the integral points in a K-subspace.
All box bounds refer to the original coordinates and to relative width. -/

@[expose] public noncomputable section
open NumberField
open scoped BigOperators

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def integralBoxSpan (U : Submodule K (Vec K n)) (B : ℝ) : Submodule K (Vec K n) :=
  Submodule.span K ((U : Set _) ∩ integralBox K n B)

theorem integralBoxSpan_le (U : Submodule K (Vec K n)) (B : ℝ) : integralBoxSpan U B ≤ U :=
  Submodule.span_le.mpr Set.inter_subset_left

theorem integralBoxSpan_mono (U : Submodule K (Vec K n)) : Monotone (integralBoxSpan U) :=
  fun _ _ h ↦ Submodule.span_mono fun _ hx ↦ ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans h⟩

/-- Every subspace is spanned by integral vectors in some finite box. -/
theorem integralBoxSpan_exhausts (U : Submodule K (Vec K n)) :
    ∃ T ≥ (1 : ℝ), integralBoxSpan U T = U := by
  classical
  let b := Module.finBasis K U
  have nonzero (i) : (b i : Vec K n) ≠ 0 := fun h ↦ b.ne_zero i (Subtype.ext h)
  let p (i) := Projectivization.mk K (b i : Vec K n) (nonzero i)
  obtain ⟨c,_,balance⟩ := balancedRepresentative K
  choose a ha box using fun i ↦ balance n (p i)
  choose t ht using fun i ↦ Projectivization.exists_smul_eq_mk_rep K (b i : Vec K n) (nonzero i)
  let T := 1 + ∑ i, max 0 (c*(p i).mulHeight)
  have size (i) : c*(p i).mulHeight ≤ T := (le_max_right ..).trans <|
    (Finset.single_le_sum (s := Finset.univ) (fun j _ ↦ le_max_left 0 (c*(p j).mulHeight))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨T,le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ le_max_left ..),
    le_antisymm (integralBoxSpan_le ..) ?_⟩
  have vec (i) : a i • (p i).rep = (a i * (t i : K)) • (b i : Vec K n) := by
    rw [← ht i,mul_smul]; rfl
  have basis_mem (i) : (b i : Vec K n) ∈ integralBoxSpan U T := by
    have h : a i • (p i).rep ∈ integralBoxSpan U T :=
      Submodule.subset_span ⟨vec i ▸ U.smul_mem _ (b i).property, (box i).1,
        fun j v ↦ ((box i).2 j v).trans (size i)⟩
    rw [vec i] at h
    exact (Submodule.smul_mem_iff _ (mul_ne_zero (ha i) (t i).ne_zero)).mp h
  intro x hx
  let y : U := ⟨x,hx⟩
  have eq := congrArg (fun w : U ↦ (w : Vec K n)) (b.sum_repr y)
  change x ∈ _
  rw [← show (y : Vec K n) = x from rfl, ← eq]
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using
    (integralBoxSpan U T).sum_mem (fun i _ ↦ (integralBoxSpan U T).smul_mem _ (basis_mem i))

theorem integer_has_large_place {x : 𝓞 K} (h : x ≠ 0) : ∃ v : InfinitePlace K, 1 ≤ v (x : K) := by
  obtain ⟨σ,hσ⟩ := NumberField.exists_conjugate_one_le_norm h
  exact ⟨InfinitePlace.mk σ,hσ⟩

theorem integralBoxSpan_lt_one (U : Submodule K (Vec K n)) {T : ℝ} (hT : T < 1) :
    integralBoxSpan U T = ⊥ := by
  apply le_antisymm _ bot_le
  apply Submodule.span_le.mpr
  intro x hx
  apply (Submodule.mem_bot K).mpr
  funext i
  change x i = 0
  by_contra ne
  let z : 𝓞 K := ⟨x i,hx.2.1 i⟩
  obtain ⟨v,hv⟩ := integer_has_large_place (x := z) (RingOfIntegers.coe_ne_zero_iff.mp ne)
  exact hT.not_ge ((one_le_pow₀ hv).trans (hx.2.2 i v))

theorem relMinimum_one_le (U : Submodule K (Vec K n)) {j : ℕ} (hj : 1 ≤ j)
    (hr : j ≤ Module.finrank K U) : 1 ≤ relMinimum U j := by
  obtain ⟨T,hT,eq⟩ := integralBoxSpan_exhausts U
  refine le_csInf ⟨T,zero_le_one.trans hT,show j ≤ Module.finrank K (integralBoxSpan U T) by rwa [eq]⟩ ?_
  intro t ht
  by_contra! h
  have le : j ≤ Module.finrank K (integralBoxSpan U t) := ht.2
  rw [integralBoxSpan_lt_one U h,finrank_bot] at le
  omega

theorem relMinimum_le_of_rank (U : Submodule K (Vec K n)) {j : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (rank : j ≤ Module.finrank K (integralBoxSpan U T)) : relMinimum U j ≤ T :=
  csInf_le ⟨0,fun _ h ↦ h.1⟩ ⟨hT,rank⟩

theorem relMinimum_mono (U : Submodule K (Vec K n)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ Module.finrank K U) : relMinimum U i ≤ relMinimum U j := by
  obtain ⟨T, hT, eq⟩ := integralBoxSpan_exhausts U
  refine le_csInf ⟨T, zero_le_one.trans hT, show j ≤ Module.finrank K (integralBoxSpan U T) by rwa [eq]⟩ ?_
  exact fun t ht ↦ relMinimum_le_of_rank U ht.1 (hij.trans ht.2)

/-- The geometric mean of the first k minima is at most that of the
whole family. The power form also applies to an empty prefix. -/
theorem minimaPrefix_pow_le (U : Submodule K (Vec K n)) {k t : ℕ} (hr : Module.finrank K U = k + t) :
    (∏ i : Fin k, relMinimum U (i.val + 1)) ^ (k + t) ≤
      (∏ i : Fin (Module.finrank K U), relMinimum U (i.val + 1)) ^ k := by
  classical
  let low (i : Fin k) := relMinimum U (i.val + 1)
  let high (j : Fin t) := relMinimum U (k + j.val + 1)
  have lowpos (i : Fin k) : 0 ≤ low i := zero_le_one.trans (relMinimum_one_le U (by omega) (by omega))
  have between (i : Fin k) (j : Fin t) : low i ≤ high j := relMinimum_mono U (by omega) (by omega)
  have cross : (∏ i, low i) ^ t ≤ (∏ j, high j) ^ k := calc
    _ = ∏ j : Fin t, ∏ i : Fin k, low i := (Fin.prod_const ..).symm
    _ ≤ ∏ j : Fin t, ∏ _i : Fin k, high j := Finset.prod_le_prod₀
      (fun _ _ ↦ Finset.prod_nonneg fun i _ ↦ lowpos i)
      (fun j _ ↦ Finset.prod_le_prod₀ (fun i _ ↦ lowpos i) (fun i _ ↦ between i j))
    _ = _ := by simp only [Fin.prod_const, Finset.prod_pow]
  rw [hr, Fin.prod_univ_add]
  change (∏ i, low i) ^ (k + t) ≤ ((∏ i, low i) * ∏ j, high j) ^ k
  rw [pow_add, mul_pow]
  exact mul_le_mul_of_nonneg_left cross (pow_nonneg (Finset.prod_nonneg fun i _ ↦ lowpos i) _)

theorem rank_of_relMinimum_lt (U : Submodule K (Vec K n)) {j : ℕ} (hr : j ≤ Module.finrank K U)
    {T : ℝ} (hT : relMinimum U j < T) : j ≤ Module.finrank K (integralBoxSpan U T) := by
  obtain ⟨b,hb,eq⟩ := integralBoxSpan_exhausts U
  obtain ⟨s,hs,hsT⟩ := exists_lt_of_csInf_lt (s := {t : ℝ | 0 ≤ t ∧ j ≤ Module.finrank K (integralBoxSpan U t)})
    ⟨b,zero_le_one.trans hb,show j ≤ Module.finrank K (integralBoxSpan U b) by rwa [eq]⟩ hT
  exact hs.2.trans (Submodule.finrank_mono (integralBoxSpan_mono U hsT.le))

/-- Integral vectors of a K-subspace as a finite free abelian group. -/
def integralSubspace (U : Submodule K (Vec K n)) : Submodule ℤ (Fin n → 𝓞 K) where
  carrier := {z | (fun i ↦ (z i : K)) ∈ U}
  zero_mem' := U.zero_mem
  add_mem' := fun hx hy ↦ U.add_mem hx hy
  smul_mem' := fun a x hx ↦ by
    change (fun i ↦ ((a • x i : 𝓞 K) : K)) ∈ U
    simpa only [zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast, Pi.smul_def, smul_eq_mul] using U.smul_mem (a:K) hx

theorem integralSubspace_rank_le (U : Submodule K (Vec K n)) :
    Module.finrank ℤ (integralSubspace U) ≤ Module.finrank ℚ K * Module.finrank K U := by
  classical
  let f : integralSubspace U →ₗ[ℤ] U :=
    { toFun := fun z ↦ ⟨fun i ↦ (z.val i : K),z.property⟩
      map_add' := by intros; rfl
      map_smul' := fun a x ↦ Subtype.ext (funext fun i ↦ by simp [zsmul_eq_mul]) }
  have inj : Function.Injective f := fun x y h ↦ Subtype.ext (funext fun i ↦
    Subtype.ext (congrFun (congrArg Subtype.val h) i))
  let b := Module.finBasis ℤ (integralSubspace U)
  have independent := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr inj)
  let : Module.Finite ℚ U := Module.Finite.trans K U
  have rational := independent.localization ℚ (nonZeroDivisors ℤ)
  rw [Module.finrank_mul_finrank ℚ K U]
  simpa using rational.fintype_card_le_finrank

end DimensionGrowth
