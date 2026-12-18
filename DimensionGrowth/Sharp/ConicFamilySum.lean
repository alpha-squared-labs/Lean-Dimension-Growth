/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicDichotomy
public import DimensionGrowth.Sharp.RealHeightSum
public import DimensionGrowth.Sharp.CappedDivisors
import Mathlib.Tactic

/-! Sum the heights of distinct conics. We only require an upper bound
for the count at each Chow height, without a parametrization by a curve. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
namespace SharpConic

theorem weights {ι : Type*} (β A : ℝ) (hb : 1/4 < β) (ha : 0 < A) :
    ∃ C > (0:ℝ), ∀ (T : Finset ι) (h : ι → ℝ), (∀ x, 1 ≤ h x) →
    (∀ R ≥ (1:ℝ), CardBound {x ∈ (T:Set _) | h x ≤ R} (A*R^β)) →
    ∀ u ≥ (1:ℝ), (T.card:ℝ) ≤ u →
      ∑ x ∈ T, (h x)^(-1/4:ℝ) ≤ C*u^(1-1/(4*β)) := by
  let k := 4*β-1
  have hk : 0 < k := by unfold k; linarith
  have bp : 0 < β := by linarith
  let c := 2*(2:ℝ)^k⁻¹
  have cp : 0 < c := by unfold c; positivity
  refine ⟨c*A+1,by positivity,?_⟩
  intro T h one num u ho size
  have up := zero_lt_one.trans_le ho
  let X := u^(1/(4*β))
  have hx : 1 ≤ X := Real.one_le_rpow ho (by positivity)
  have xp := zero_lt_one.trans_le hx
  let g x := (h x)^(1/4:ℝ)
  have go x : 1 ≤ g x := Real.one_le_rpow (one x) (by norm_num)
  have low (t : ℝ) (ht : 1 ≤ t) (_ : t ≤ X) :
      CardBound {x ∈ (T : Set _) | g x ≤ t} (A*t^(k+1)) := by
    have tp := zero_lt_one.trans_le ht
    refine ((num (t^4) (one_le_pow₀ ht)).subset ?_).weaken ?_
    · rintro x ⟨mem,le⟩
      refine ⟨mem,?_⟩
      have eq : g x ^ 4 = h x := by
        unfold g
        rw [←Real.rpow_mul_natCast (zero_le_one.trans (one x))]
        norm_num
      exact eq.symm.le.trans (pow_le_pow_left₀ (zero_le_one.trans (go x)) le _)
    · rw [←Real.rpow_natCast_mul tp.le,show k+1=4*β by unfold k; ring]
      norm_num
  let S := T.filter fun x ↦ g x ≤ X
  let R := T.filter fun x ↦ ¬g x ≤ X
  have small := heightInitialReal k hk ha g go T X hx low S
    (fun x hx ↦ ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)
  have big : ∑ x ∈ R, (g x)⁻¹ ≤ u*X⁻¹ := calc
    _ ≤ ∑ _x ∈ R, X⁻¹ := Finset.sum_le_sum fun x hx ↦ inv_anti₀ xp
      (le_of_not_ge (Finset.mem_filter.mp hx).2)
    _ = (R.card:ℝ)*X⁻¹ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_filter_le ..)).trans size) (by positivity)
  have split : (∑ x ∈ S,(g x)⁻¹)+(∑ x ∈ R,(g x)⁻¹) = ∑ x ∈ T,(g x)⁻¹ :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have pow : X^k = u^(1-1/(4*β)) := by
    unfold X
    rw [←Real.rpow_mul up.le,show 1/(4*β)*k = 1-1/(4*β) by unfold k; field_simp]
  have eq : u*X⁻¹ = u^(1-1/(4*β)) := by rw [Real.rpow_sub up,Real.rpow_one,div_eq_mul_inv]
  calc
    _ = ∑ x ∈ T, (g x)⁻¹ := Finset.sum_congr rfl fun x _ ↦ by
      rw [show (-1/4:ℝ) = -(1/4) by norm_num,Real.rpow_neg (zero_le_one.trans (one x))]
    _ ≤ c*A*X^k+u*X⁻¹ := split.symm.trans_le (add_le_add small big)
    _ = _ := by rw [pow,eq,add_mul,one_mul]

def familyBound {K : Type} [Field K] [NumberField K] (F : Poly K 4) (β A : ℝ) : Prop :=
  ∀ R ≥ (1:ℝ), CardBound {V : Set (Vec (Alg K) 4) | smoothConic (K:=K) V ∧
    (∀ x ∈ V, eval x (geometric F) = 0) ∧ ∃ Ψ : Poly K 6, chowConic V Ψ ∧ coeffHeight Ψ ≤ R}
    (A*R^β)

end SharpConic
open SharpConic

def Claim.sharpConicCollection : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (β A η : ℝ), 1/4 < β → 0 < A → 0 < η →
    ∃ C > (0:ℝ), ∀ F : Poly K 4, familyBound F β A → ∀ T ≥ (2:ℝ),
    ∀ S : Finset (Set (Vec (Alg K) 4)),
    (∀ V ∈ S, smoothConic (K:=K) V ∧ (∀ x ∈ V, eval x (geometric F) = 0) ∧
      ∃ Ψ : Poly K 6, chowConic V Ψ) →
    ∀ u ≥ (1:ℝ), (S.card:ℝ) ≤ u →
      CardBound (atHeight {p : Point K 4 | ∃ V ∈ S, p ∈ descPoints V} T)
        (C*T^η*(u + T*u^(1-1/(4*β))))

theorem Result.sharpConicCollection : Claim.sharpConicCollection := by
  intro K _ _ β A η hb ha hη
  obtain ⟨c,hc,count⟩ := sharpConicHeight K η hη
  obtain ⟨L,hl,sum⟩ := weights (ι:=Set (Vec (Alg K) 4)) β A hb ha
  refine ⟨c*(1+L),by positivity,?_⟩
  intro F family T ht S con u hu size
  have tp : 0 < T := by linarith
  have up := zero_lt_one.trans_le hu
  let Ψ (V : Set (Vec (Alg K) 4)) : Poly K 6 := if h : V ∈ S then (con _ h).2.2.choose else 0
  have chow V (hv : V ∈ S) : chowConic V (Ψ V) := by
    unfold Ψ
    rw [dite_eq_left hv]
    exact (con _ hv).2.2.choose_spec
  let h V := coeffHeight (Ψ V)
  have total := sum S h (fun _ ↦ Height.one_le_mulHeight _) (fun R hr ↦
    (family R hr).subset (fun V mem ↦ ⟨(con _ mem.1).1,(con _ mem.1).2.1,Ψ V,chow V mem.1,mem.2⟩)) u hu size
  let w V := c*T^η*(1+T*(h V)^(-1/4:ℝ))
  have cost := SharpCaps.sumCover S (fun V ↦ atHeight (descPoints (K:=K) V) T) w
    (fun V hv ↦ count _ (Ψ V) (con V hv).1 (chow _ hv) T ht)
  refine (cost.subset ?_).weaken ?_
  · rintro p ⟨⟨V,hv,hp⟩,le⟩
    exact ⟨V,hv,hp,le⟩
  · unfold w
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,←Finset.mul_sum]
    calc
      _ ≤ c*T^η*(u+T*(L*u^(1-1/(4*β)))) := mul_le_mul_of_nonneg_left
        (add_le_add size (mul_le_mul_of_nonneg_left total tp.le)) (by positivity)
      _ ≤ _ := by
        linarith only [show 0 ≤ c*L*T^η*u by positivity,
          show 0 ≤ c*T^η*T*u^(1-1/(4*β)) by positivity]

end DimensionGrowth
