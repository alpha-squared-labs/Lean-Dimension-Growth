/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.FrameCount
public import DimensionGrowth.Sharp.QuarticSlice
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import Mathlib.Tactic

/-! Summation of reciprocal heights below a cutoff in the superlinear
case. The counting premise is only used at heights up to the cutoff. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth

theorem heightInitial {α : Type*} (k : ℕ) (hk : 1 ≤ k) {H : ℝ} (hp : 0 < H)
    (h : α → ℝ) (one : ∀ x, 1 ≤ h x) (S : Set α) (D : ℝ) (hd : 1 ≤ D)
    (count : ∀ R, 1 ≤ R → R ≤ D → CardBound {x ∈ S | h x ≤ R} (H*R^(k+1)))
    (T : Finset α) (incl : ∀ x ∈ T, x ∈ S ∧ h x ≤ D) :
    ∑ x ∈ T, (h x)⁻¹ ≤ 4*H*D^k := by
  obtain ⟨N,cap⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  induction N generalizing D T with
  | zero => rw [pow_zero] at cap; linarith
  | succ N ih =>
    have dp := zero_lt_one.trans_le hd
    let A := T.filter fun x ↦ h x ≤ D/2
    let B := T.filter fun x ↦ ¬h x ≤ D/2
    have split : (∑ x ∈ A, (h x)⁻¹) + (∑ x ∈ B, (h x)⁻¹) = ∑ x ∈ T, (h x)⁻¹ :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have inside : ↑B ⊆ {x ∈ S | h x ≤ D} := fun _ hx ↦ incl _ (Finset.mem_filter.mp hx).1
    have size : (B.card:ℝ) ≤ H*D^(k+1) := by simpa using ((count _ hd le_rfl).subset inside).2
    have last : (∑ x ∈ B, (h x)⁻¹) ≤ 2*H*D^k := calc
      _ ≤ ∑ _x ∈ B, (D/2)⁻¹ := Finset.sum_le_sum fun _ hx ↦
        inv_anti₀ (by positivity) (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _ = (B.card:ℝ)*(D/2)⁻¹ := by simp
      _ ≤ H*D^(k+1)*(D/2)⁻¹ := mul_le_mul_of_nonneg_right size (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
    have first : ∑ x ∈ A, (h x)⁻¹ ≤ 2*H*D^k := by
      by_cases small : D/2 < 1
      · have empty : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          (fun x hx ↦ small.not_ge ((one x).trans (Finset.mem_filter.mp hx).2))
        rw [empty,Finset.sum_empty]
        positivity
      have bound := ih (D/2) (le_of_not_gt small)
        (fun R hr smallR ↦ count R hr (smallR.trans (by linarith))) A
        (fun x hx ↦ ⟨(incl x (Finset.mem_filter.mp hx).1).1,(Finset.mem_filter.mp hx).2⟩)
        (by rw [pow_succ] at cap; linarith)
      apply bound.trans
      rw [div_pow]
      have p : (2:ℝ) ≤ 2^k := le_self_pow₀ (by norm_num) (by omega)
      apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
        (pow_nonneg dp.le k) (by norm_num : (0:ℝ)<2) p) (by positivity : 0 ≤ 4*H)).trans_eq
      ring
    rw [←split]
    exact (add_le_add first last).trans_eq (by ring)

theorem lineFamilyBudget (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : 1 ≤ k) :
    ∃ C > (0:ℝ), ∀ (S : Set (Submodule K (Vec K n))) (D H : ℝ), 1 ≤ D → 0 < H →
      (∀ U ∈ S, finrank K U = 2) →
      (∀ R, 1 ≤ R → R ≤ D → CardBound {U ∈ S | planeHeight U ≤ R} (H*R^(k+1))) →
      ∀ B ≥ (2:ℝ), CardBound (atHeight {p | ∃ U ∈ S, planeHeight U ≤ D ∧ p ∈ linearPoints U} B)
        (C*H*(D^(k+1)+B^2*D^k)) := by
  obtain ⟨a,ha,lines⟩ := lineCount K n
  refine ⟨4*a,by positivity,?_⟩
  intro S D H hd hp ranks count B hb
  have total := count D hd le_rfl
  let T := total.1.toFinset
  have incl (x) : x ∈ T ↔ x ∈ S ∧ planeHeight x ≤ D := total.1.mem_toFinset
  have sum := heightInitial k hk hp planeHeight (fun _ ↦ Height.one_le_mulHeight _) S D hd
    count T (fun _ hx ↦ (incl _).mp hx)
  have paid := finiteLineFamily T id ha.le sum (fun U hu ↦ lines U (ranks U ((incl U).mp hu).1) B hb)
  refine (paid.subset ?_).weaken ?_
  · rintro q ⟨⟨U,mem,height,on⟩,small⟩
    exact ⟨⟨U,(incl U).mpr ⟨mem,height⟩,on⟩,small⟩
  · have size : (T.card:ℝ) ≤ H*D^(k+1) := by
      simpa only [T, ←Set.ncard_eq_toFinset_card] using total.2
    have dp := zero_lt_one.trans_le hd
    calc
      _ ≤ a*(H*D^(k+1)+B^2*(4*H*D^k)) :=
        mul_le_mul_of_nonneg_left (add_le_add size le_rfl) ha.le
      _ ≤ _ := by linarith only [show 0 ≤ a*H*D^(k+1) by positivity]

def Claim.sharpGrassmannBudget : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n →
    ∃ C > (0:ℝ), ∀ D ≥ (1:ℝ), ∀ B ≥ (2:ℝ),
      CardBound (atHeight {p | ∃ U : Submodule K (Vec K n), finrank K U = 2 ∧
        planeHeight U ≤ D ∧ p ∈ linearPoints U} B) (C*(D^n+B^2*D^(n-1)))

theorem Result.sharpGrassmannBudget : Claim.sharpGrassmannBudget := by
  intro K _ _ n hn
  obtain ⟨H,hH,subspaces⟩ := Result.sharpFrameCount K n 2
  obtain ⟨C,hC,budget⟩ := lineFamilyBudget K n (n-1) (by omega)
  refine ⟨C*H,by positivity,?_⟩
  intro D hd B hb
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at budget
  exact budget {U | finrank K U = 2} D H hd hH (fun _ h ↦ h) (fun R hr _ ↦ subspaces R hr) B hb

end DimensionGrowth
