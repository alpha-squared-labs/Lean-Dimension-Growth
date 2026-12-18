/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticDivisors
public import DimensionGrowth.Sharp.SurfaceOffLines
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import Mathlib.Tactic

/-! The surface parameter T is independent of the ambient height B.
Long lines are selected and counted using the original Plücker height. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

theorem finiteLineFamily {K : Type} [Field K] [NumberField K] {n : ℕ} {α : Type}
    (T : Finset α) (U : α → Submodule K (Vec K n)) {B c A : ℝ}
    (hc : 0 ≤ c) (sum : ∑ i ∈ T, (planeHeight (U i))⁻¹ ≤ A)
    (lines : ∀ i ∈ T, CardBound (atHeight (linearPoints (U i)) B) (c*(1+B^2/planeHeight (U i)))) :
    CardBound (atHeight {q | ∃ i ∈ T, q ∈ linearPoints (U i)} B) (c*((T.card:ℝ)+B^2*A)) := by
  let S := atHeight {q | ∃ i ∈ T, q ∈ linearPoints (U i)} B
  let points (i : T) := atHeight (linearPoints (U i.val)) B
  have sub : S ⊆ ⋃ i, points i := by
    rintro q ⟨⟨i,mem,hq⟩,ht⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,mem⟩,hq,ht⟩
  have finite := Set.finite_iUnion fun i : T ↦ (lines i.val i.property).1
  refine ⟨finite.subset sub,?_⟩
  calc
    (S.ncard:ℝ) ≤ ∑ i, ((points i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype points)
    _ ≤ ∑ i : T, c*(1+B^2/planeHeight (U i.val)) := Finset.sum_le_sum fun i _ ↦ (lines i.val i.property).2
    _ = c*((T.card:ℝ)+B^2*∑ i ∈ T, (planeHeight (U i))⁻¹) := by
      rw [Finset.sum_coe_sort T (fun i ↦ c*(1+B^2/planeHeight (U i))),← Finset.mul_sum]
      simp [div_eq_mul_inv,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by gcongr

def Claim.quarticSlice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    ∃ M > (0:ℝ), ∃ C > (0:ℝ), ∃ A > (0:ℝ), ∀ F : Poly K 4, geoForm 4 F → ∀ T ≥ (2:ℝ),
      ∃ S : Finset (Submodule K (Vec K 4)), ↑S ⊆ surfaceLines F ∧
        (S.card:ℝ) ≤ M*T^(3/4:ℝ) ∧
        CardBound {p ∈ atHeight (hypersurface F) T | ∀ U ∈ S, p ∉ linearPoints U} (C*T^(7/4:ℝ)) ∧
        ∀ (L : Vec K 4 →ₗ[K] Vec K n), Function.Injective L → ∀ B ≥ (2:ℝ), ∀ D ≥ (1:ℝ),
          CardBound (atHeight {q | ∃ U ∈ S, D < planeHeight (U.map L) ∧ q ∈ linearPoints (U.map L)} B)
            (A*(T^(3/4:ℝ)+B^2/Real.sqrt D))

theorem Result.quarticSlice : Claim.quarticSlice := by
  intro K _ _ n
  obtain ⟨H,hH,divisors⟩ := Result.quarticDivisors K 1
  obtain ⟨M,hM,C,hC,off⟩ := Result.sharpSurfaceOffLines K 4 le_rfl
  obtain ⟨a,ha,lines⟩ := lineCount K n
  refine ⟨M,hM,C,hC,a*(M+4*H),by positivity,?_⟩
  intro F geo T ht
  obtain ⟨S,incl,size,exc⟩ := off F geo T ht
  refine ⟨S,incl,size,exc,?_⟩
  intro L inj B hb D hd
  let R := S.filter fun U ↦ D < planeHeight (U.map L)
  have tail := (divisors n L inj F geo).2.1 D hd R (fun U h ↦
    ⟨incl (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩)
  have per (U) (hu : U ∈ R) : finrank K (U.map L) = 2 :=
    (Submodule.equivMapOfInjective L inj U).finrank_eq.symm.trans (incl (Finset.mem_filter.mp hu).1).1
  have paid := finiteLineFamily R (fun U ↦ U.map L) ha.le tail (fun U h ↦ lines _ (per U h) B hb)
  refine (paid.subset ?_).weaken ?_
  · rintro q ⟨⟨U,mem,big,on⟩,small⟩
    exact ⟨⟨U,Finset.mem_filter.mpr ⟨mem,big⟩,on⟩,small⟩
  · have cap : (R.card:ℝ) ≤ M*T^(3/4:ℝ) := (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans size
    have tp : 0 < T := by linarith
    calc
      _ ≤ a*(M*T^(3/4:ℝ)+B^2*(4*H/Real.sqrt D)) :=
        mul_le_mul_of_nonneg_left (add_le_add cap le_rfl) ha.le
      _ = a*(M*T^(3/4:ℝ)+4*H*(B^2/Real.sqrt D)) := by ring
      _ ≤ a*((M+4*H)*T^(3/4:ℝ)+(M+4*H)*(B^2/Real.sqrt D)) := by
        gcongr <;> linarith
      _ = _ := by ring

end DimensionGrowth
