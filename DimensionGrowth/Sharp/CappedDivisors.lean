/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.SmallDivisors
public import DimensionGrowth.Sharp.SurfaceOffLines
import Mathlib.Tactic

/-! A cap on the number of selected points per divisor survives a change
of coordinates. It can be combined with the intrinsic height estimate. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
namespace SharpCaps
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
def cap (F : Poly K n) (S : Set (Point K n)) (r : ℕ) (W : ℝ) : Prop :=
  ∀ U : Submodule K (Vec K n), finrank K U = r → (∀ x ∈ U, eval x F = 0) →
    CardBound (S ∩ linearPoints U) (W^2)

omit [NumberField K] in
theorem cap.subset {F : Poly K n} {S T : Set (Point K n)} {r : ℕ} {W : ℝ}
    (h : cap F S r W) (sub : T ⊆ S) : cap F T r W :=
  fun U dim van ↦ (h U dim van).subset (fun _ x ↦ ⟨sub x.1,x.2⟩)

theorem sumCover {α ι : Type*} (T : Finset ι) (f : ι → Set α) (w : ι → ℝ)
    (each : ∀ i ∈ T, CardBound (f i) (w i)) :
    CardBound {x | ∃ i ∈ T, x ∈ f i} (∑ i ∈ T, w i) := by
  let g (i : T) := f i.val
  have total : CardBound (⋃ i, g i) (∑ i ∈ T, w i) := by
    refine ⟨Set.finite_iUnion fun i ↦ (each i.val i.property).1,?_⟩
    calc
      _ ≤ ∑ i, ((g i).ncard:ℝ) := by exact_mod_cast Set.ncard_iUnion_le_of_fintype g
      _ ≤ ∑ i : T, w i.val := Finset.sum_le_sum fun i _ ↦ (each i.val i.property).2
      _ = _ := Finset.sum_coe_sort T w
  exact total.subset (by rintro x ⟨i,h,mem⟩; exact Set.mem_iUnion.mpr ⟨⟨i,h⟩,mem⟩)

end SharpCaps
open SharpCaps

def Claim.quarticCappedDivisors : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), ∃ C > (0:ℝ), ∀ F : Poly K (d+3), geoForm 4 F →
    ∀ B W : ℝ, 1 ≤ B → 0 < W → ∀ S ⊆ atHeight (hypersurface F) B, cap F S (d+1) W →
    ∀ T : Finset (Submodule K (Vec K (d+3))), ↑T ⊆ linearDivisors F →
      CardBound {p ∈ S | ∃ U ∈ T, p ∈ linearPoints U}
       (C*((T.card:ℝ)*B^d+W*B^(((d:ℝ)+1)/2)))

theorem Result.quarticCappedDivisors : Claim.quarticCappedDivisors := by
  intro K _ _ d
  obtain ⟨c,one,linear⟩ := linearSpacePoint_height_count K (d+3) d
  obtain ⟨H,hH,heights⟩ := Result.quarticDivisors K d
  have cp := zero_lt_one.trans_le one
  refine ⟨c+H+5*c*H,by positivity,?_⟩
  intro F geo B W hb hw S sub bound T incl
  obtain ⟨count,tail,total⟩ := heights _ LinearMap.id Function.injective_id F geo
  simp only [Submodule.map_id] at count tail total
  have bp := zero_lt_one.trans_le hb
  let X := B^(((d:ℝ)+1)/2)
  have xp : 0 < X := by dsimp [X]; positivity
  have sq : X^2 = B^(d+1) := by
    dsimp only [X]
    rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_natCast B (d+1)]
    push_cast
    ring_nf
  let D := (X/W)^2
  have dp : 0 < D := by unfold D; positivity
  have root : Real.sqrt D = X/W := Real.sqrt_sq (by positivity)
  let P := T.filter fun U ↦ planeHeight U ≤ D
  let Q := T.filter fun U ↦ ¬planeHeight U ≤ D
  have num : (P.card:ℝ) ≤ H*(X/W) := by
    by_cases h : 1 ≤ D
    · rw [←root]
      have inside : ↑P ⊆ {U ∈ linearDivisors F | planeHeight U ≤ D} :=
        fun _ hu ↦ ⟨incl (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩
      simpa using ((count D h).subset inside).2
    · have empty : P = ∅ := Finset.eq_empty_of_forall_notMem fun _ hu ↦
        h ((Height.one_le_mulHeight _).trans (Finset.mem_filter.mp hu).2)
      rw [empty,Finset.card_empty,Nat.cast_zero]
      positivity
  have qs : ∑ U ∈ Q, (planeHeight U)⁻¹ ≤ 5*H/(X/W) := by
    by_cases h : 1 ≤ D
    · rw [←root]
      exact (tail D h Q (fun U hu ↦
        ⟨incl (Finset.mem_filter.mp hu).1,lt_of_not_ge (Finset.mem_filter.mp hu).2⟩)).trans
          (div_le_div_of_nonneg_right (by linarith) (by positivity))
    · have y : X/W ≤ 1 := by rw [←root]; exact Real.sqrt_le_one.mpr (le_of_not_ge h)
      exact (total Q (fun _ hu ↦ incl (Finset.mem_filter.mp hu).1)).trans
        (le_div_self (by positivity) (by positivity) y)
  let f (U) := S ∩ linearPoints U
  have small := sumCover P f (fun _ ↦ W^2) fun U hu ↦
    bound U (incl (Finset.mem_filter.mp hu).1).1 (incl (Finset.mem_filter.mp hu).1).2
  have large := sumCover Q f (fun U ↦ c*(B^d+B^(d+1)/planeHeight U)) fun U hu ↦
    (linear U (incl (Finset.mem_filter.mp hu).1).1 B hb).subset (fun _ h ↦ ⟨h.2,(sub h.1).2⟩)
  have qn : (Q.card:ℝ) ≤ T.card := Nat.cast_le.mpr (Finset.card_filter_le ..)
  refine ((small.union large).subset ?_).weaken ?_
  · rintro p ⟨mem,U,hu,onU⟩
    by_cases low : planeHeight U ≤ D
    · exact Or.inl ⟨U,Finset.mem_filter.mpr ⟨hu,low⟩,mem,onU⟩
    · exact Or.inr ⟨U,Finset.mem_filter.mpr ⟨hu,low⟩,mem,onU⟩
  · simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
    calc
      _ ≤ H*(X/W)*W^2+c*((T.card:ℝ)*B^d+B^(d+1)*(5*H/(X/W))) := by gcongr
      _ = c*((T.card:ℝ)*B^d)+(H+5*c*H)*(W*X) := by rw [←sq]; field_simp; ring
      _ ≤ _ := by
        change _ ≤ (c+H+5*c*H)*((T.card:ℝ)*B^d+W*X)
        rw [mul_add (c+H+5*c*H)]
        gcongr <;> nlinarith

end DimensionGrowth
