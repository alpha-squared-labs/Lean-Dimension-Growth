/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CubicTail
import Mathlib.Tactic

/-! A per-divisor cap W³ gives the mixed term W times the two-thirds power
of the intrinsic volume. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpCaps

def Claim.cubicCappedDivisors : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), ∃ C > (0:ℝ), ∀ F : Poly K (d+3), geoForm 3 F →
    ∀ B W : ℝ, 1 ≤ B → 0 < W → ∀ S ⊆ atHeight (hypersurface F) B, cap F S (d+1) (Real.sqrt (W^3)) →
    ∀ T : Finset (Submodule K (Vec K (d+3))), ↑T ⊆ linearDivisors F →
      CardBound {p ∈ S | ∃ U ∈ T, p ∈ linearPoints U}
       (C*((T.card:ℝ)*B^d+W*B^(((d:ℝ)+1)*2/3)))

theorem Result.cubicCappedDivisors : Claim.cubicCappedDivisors := by
  intro K _ _ d
  obtain ⟨c,one,linear⟩ := linearSpacePoint_height_count K (d+3) d
  obtain ⟨H,hH,heights⟩ := cubicDivisorCount K d
  have cp := zero_lt_one.trans_le one
  refine ⟨c+H+8*c*H,by positivity,?_⟩
  intro F geo B W hb hw S sub bound T incl
  have count := heights F geo
  have bp := zero_lt_one.trans_le hb
  let X := B^(((d:ℝ)+1)/3)
  have xp : 0 < X := by dsimp [X]; positivity
  have cube : X^3 = B^(d+1) := by
    dsimp only [X]
    rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_natCast B (d+1)]
    push_cast
    ring_nf
  have sq : X^2 = B^(((d:ℝ)+1)*2/3) := by
    dsimp only [X]
    rw [←Real.rpow_mul_natCast bp.le]
    push_cast
    ring_nf
  let D := X/W
  have dp : 0 < D := by unfold D; positivity
  let P := T.filter fun U ↦ planeHeight U ≤ D^3
  let Q := T.filter fun U ↦ ¬planeHeight U ≤ D^3
  have num : (P.card:ℝ) ≤ H*D^2 := by
    have inside : ↑P ⊆ {U ∈ linearDivisors F | planeHeight U ≤ D^3} :=
      fun _ hu ↦ ⟨incl (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩
    simpa using ((count D dp).subset inside).2
  have qs := cubicTail hH planeHeight (linearDivisors F) count D dp Q (fun U hu ↦
    ⟨incl (Finset.mem_filter.mp hu).1,lt_of_not_ge (Finset.mem_filter.mp hu).2⟩)
  let f (U) := S ∩ linearPoints U
  have small := sumCover P f (fun _ ↦ (Real.sqrt (W^3))^2) fun U hu ↦
    bound U (incl (Finset.mem_filter.mp hu).1).1 (incl (Finset.mem_filter.mp hu).1).2
  simp only [Real.sq_sqrt (by positivity : 0 ≤ W^3)] at small
  have large := sumCover Q f (fun U ↦ c*(B^d+B^(d+1)/planeHeight U)) fun U hu ↦
    (linear U (incl (Finset.mem_filter.mp hu).1).1 B hb).subset (fun _ h ↦ ⟨h.2,(sub h.1).2⟩)
  have qn : (Q.card:ℝ) ≤ T.card := Nat.cast_le.mpr (Finset.card_filter_le ..)
  refine ((small.union large).subset ?_).weaken ?_
  · rintro p ⟨mem,U,hu,onU⟩
    by_cases low : planeHeight U ≤ D^3
    · exact Or.inl ⟨U,Finset.mem_filter.mpr ⟨hu,low⟩,mem,onU⟩
    · exact Or.inr ⟨U,Finset.mem_filter.mpr ⟨hu,low⟩,mem,onU⟩
  · simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
    calc
      _ ≤ H*D^2*W^3+c*((T.card:ℝ)*B^d+B^(d+1)*(8*H/D)) := by gcongr
      _ = c*((T.card:ℝ)*B^d)+(H+8*c*H)*(W*X^2) := by rw [←cube]; dsimp [D]; field_simp; ring
      _ ≤ _ := by
        rw [div_eq_mul_inv] at sq
        rw [←sq]
        rw [mul_add (c+H+8*c*H)]
        gcongr <;> nlinarith

end DimensionGrowth
