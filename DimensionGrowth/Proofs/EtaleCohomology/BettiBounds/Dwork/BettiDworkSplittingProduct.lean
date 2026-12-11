/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic

/-! The additive case of the full splitting product (2.6) and the
coefficient estimate from (2.5)–(2.7) of Adolphson–Sperber. Products
are formal series, so each coefficient involves a finite convolution. -/
@[expose] public noncomputable section
open Finset MvPowerSeries IsUltrametricDist
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [Fintype J] [NormedField K] [IsUltrametricDist K]

def dworkWeight (i : J →₀ ℕ) : ℕ := ∑ j,i j

theorem dworkWeight_add (i j : J →₀ ℕ) : dworkWeight (i+j)=dworkWeight i+dworkWeight j := by
  simp [dworkWeight,sum_add_distrib]

theorem dworkWeight_smul (n : ℕ) (i : J →₀ ℕ) : dworkWeight (n • i)=n*dworkWeight i := by
  simp [dworkWeight,Finset.mul_sum]

def DworkCoefficientBound (ρ : ℝ) (F : MvPowerSeries J K) : Prop :=
  ∀ t, ‖coeff t F‖≤ρ^(dworkWeight t)

theorem DworkCoefficientBound.mul {ρ : ℝ} (nonneg : 0≤ρ) {F G : MvPowerSeries J K}
    (hF : DworkCoefficientBound ρ F) (hG : DworkCoefficientBound ρ G) : DworkCoefficientBound ρ (F*G) := by
  intro t
  rw [coeff_mul]
  apply norm_sum_le_of_forall_le_of_nonneg (pow_nonneg nonneg _)
  intro v hv
  have eq := mem_antidiagonal.mp hv
  rw [←eq,dworkWeight_add,pow_add,norm_mul]
  exact mul_le_mul (hF _) (hG _) (norm_nonneg _) (pow_nonneg nonneg _)

theorem DworkCoefficientBound.prod {A : Type} {ρ : ℝ} (nonneg : 0≤ρ) (s : Finset A)
    (F : A → MvPowerSeries J K) (h : ∀ i∈s,DworkCoefficientBound ρ (F i)) :
    DworkCoefficientBound ρ (∏ i∈s,F i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro t
    simp only [prod_empty,coeff_one]
    by_cases z : t=0
    · simp [z,dworkWeight]
    · simpa [z] using pow_nonneg nonneg (dworkWeight t)
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul nonneg (ih (fun x hx ↦ h x (mem_insert_of_mem hx)))

/-- The formal series θ(a X^w) of one nonconstant monomial. -/
def dworkMonomialFactor (B : ℕ → K) (a : K) (w : J →₀ ℕ) : MvPowerSeries J K :=
  fun t ↦ if h : ∃ n : ℕ,n • w=t then B h.choose*a^h.choose else 0

omit [IsUltrametricDist K] in
theorem dworkMonomialFactor_coeff (B : ℕ → K) (a : K) {w : J →₀ ℕ} (live : w≠0) (n : ℕ) :
    coeff (n • w) (dworkMonomialFactor B a w)=B n*a^n := by
  have witness : ∃ m : ℕ,m • w=n • w := ⟨n,rfl⟩
  have pos : ∃ j,w j≠0 := by
    by_contra! h; exact live (Finsupp.ext h)
  obtain ⟨j,hj⟩ := pos
  have eq := DFunLike.congr_fun witness.choose_spec j
  have uniq : witness.choose=n := by
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hj) (by simpa using eq)
  change (if h : ∃ m : ℕ,m • w=n • w then B h.choose*a^h.choose else 0)=_
  rw [dite_eq_left witness,uniq]

omit [IsUltrametricDist K] in
private theorem monomialBound {ρ : ℝ} (hr : 0≤ρ) (one : ρ≤1) (D : ℕ) (B : ℕ → K)
    (decay : ∀ n,‖B n‖≤ρ^(D*n)) (a : K) (unit : ‖a‖≤1) (w : J →₀ ℕ) (deg : dworkWeight w≤D) :
    DworkCoefficientBound ρ (dworkMonomialFactor B a w) := by
  intro t
  change ‖(if h : ∃ m : ℕ,m • w=t then B h.choose*a^h.choose else 0)‖≤_
  split_ifs with h
  · rw [norm_mul,norm_pow]
    calc
      _ ≤ ρ^(D*h.choose)*1 := mul_le_mul (decay _) (pow_le_one₀ (norm_nonneg _) unit) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_one,←congrArg dworkWeight h.choose_spec,dworkWeight_smul]
        exact pow_le_pow_of_le_one hr one (by nlinarith [Nat.mul_le_mul_left h.choose deg])
  · simpa using pow_nonneg hr (dworkWeight t)

/-- The coefficient bound for a lift of the nonconstant part of f.
The coefficients may be any integral lifts, including Teichmüller lifts. -/
theorem dworkSplittingProduct_bound {k : Type} [Field k] (f : MvPolynomial J k) (D : ℕ)
    (degree : f.totalDegree≤D) (a : k → K) (integral : ∀ c,‖a c‖≤1)
    (ρ : ℝ) (hr : 0≤ρ) (one : ρ≤1) (B : ℕ → K) (decay : ∀ n,‖B n‖≤ρ^(D*n)) :
    DworkCoefficientBound ρ (∏ w ∈ f.support.erase 0,dworkMonomialFactor B (a (f.coeff w)) w) := by
  apply DworkCoefficientBound.prod hr
  intro w hw
  apply monomialBound hr one D B decay _ (integral _) w
  have bound := (MvPolynomial.le_totalDegree (mem_erase.mp hw).2).trans degree
  simpa only [dworkWeight,Finsupp.sum_fintype w (fun _ (e : ℕ) ↦ e) (fun _ ↦ rfl)] using bound

end DimensionGrowth.BettiPhaseGraph
