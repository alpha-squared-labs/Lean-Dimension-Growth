/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.Tactic

/-! Composition of the coefficient-extraction Frobenius, acting on whole
formal power series. Each output coordinate is a finite convolution. -/
@[expose] public noncomputable section
open Finset MvPowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [CommRing K]

def dworkExtract (q : ℕ) (G : MvPowerSeries J K) : MvPowerSeries J K :=
  fun t ↦ coeff (q • t) G

@[simp] theorem coeff_dworkExtract (q : ℕ) (G : MvPowerSeries J K) (t : J →₀ ℕ) :
    coeff t (dworkExtract q G)=coeff (q • t) G := rfl

theorem dworkExtract_comp (q m : ℕ) (G : MvPowerSeries J K) :
    dworkExtract q (dworkExtract m G)=dworkExtract (m*q) G := by
  ext t
  simp [mul_smul]

theorem dworkExtract_expand_mul (q : ℕ) (pos : q≠0) (G H : MvPowerSeries J K) :
    dworkExtract q ((expand q pos G)*H)=G*dworkExtract q H := by
  classical
  ext t
  rw [coeff_dworkExtract,coeff_mul,coeff_mul]
  let b : (J →₀ ℕ) × (J →₀ ℕ) ↪ (J →₀ ℕ) × (J →₀ ℕ) :=
    { toFun z := (q • z.1,q • z.2)
      inj' := by
        intro v w eqn
        exact Prod.ext ((nsmul_right_inj pos).mp (congrArg Prod.fst eqn))
          ((nsmul_right_inj pos).mp (congrArg Prod.snd eqn)) }
  have sub : (antidiagonal t).map b⊆antidiagonal (q • t) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    exact mem_antidiagonal.mpr ((smul_add q z.1 z.2).symm.trans (congrArg (q • ·) (mem_antidiagonal.mp hz)))
  rw [←sum_subset sub]
  · rw [sum_map]
    apply sum_congr rfl
    intro z _
    change coeff (q • z.1) (expand q pos G)*_=_
    rw [coeff_expand_smul]
    rfl
  · intro z hz miss
    apply mul_eq_zero_of_left
    by_contra live
    obtain ⟨a,_,ha⟩ := support_expand_subset q pos G (show z.1∈(expand q pos G).support from live)
    have eqn := mem_antidiagonal.mp hz
    have le : a≤t := by
      intro i
      have bound : (q • a) i≤(q • t) i := by
        change q • a=z.1 at ha
        rw [ha,←eqn]
        exact Nat.le_add_right _ _
      exact Nat.le_of_mul_le_mul_left (by simpa using bound) (Nat.pos_of_ne_zero pos)
    have pair : b (a,t-a)=z := by
      apply Prod.ext ha
      apply add_left_cancel (a:=z.1)
      change z.1+q • (t-a)=z.1+z.2
      rw [eqn,←ha,←smul_add,add_tsub_cancel_of_le le]
    exact miss (mem_map.mpr ⟨(a,t-a),mem_antidiagonal.mpr (add_tsub_cancel_of_le le),pair⟩)

def dworkFrobenius (q : ℕ) (G H : MvPowerSeries J K) := dworkExtract q (G*H)

def dworkFrobeniusProduct (q : ℕ) (pos : q≠0) (G : MvPowerSeries J K) (m : ℕ) :=
  ∏ i∈range m,expand (q^i) (pow_ne_zero _ pos) G

theorem dworkFrobenius_iterate (q : ℕ) (pos : q≠0) (G H : MvPowerSeries J K) (m : ℕ) :
    (dworkFrobenius q G)^[m] H=dworkFrobenius (q^m) (dworkFrobeniusProduct q pos G m) H := by
  induction m with
  | zero =>
    ext t
    simp [dworkFrobenius,dworkFrobeniusProduct]
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [dworkFrobenius,dworkFrobeniusProduct,prod_range_succ]
    rw [←dworkExtract_expand_mul (q^m) (pow_ne_zero _ pos),dworkExtract_comp,pow_succ]
    congr 1
    ring

end DimensionGrowth.BettiPhaseGraph
