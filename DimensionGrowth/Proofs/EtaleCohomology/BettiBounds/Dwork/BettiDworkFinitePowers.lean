/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFiniteDeterminants
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFrobeniusIteration
import Mathlib.Tactic

/-! Each coordinate of a Frobenius power stabilizes on finite sections.
Multiplication of formal series uses only the finite antidiagonal of the
requested index, even when the starting series has infinite support. -/
@[expose] public noncomputable section
open Finset Filter MvPowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [NormedField K]

def dworkSectionVector (T : Finset (J →₀ ℕ)) (x : T → K) : MvPowerSeries J K :=
  ∑ i : T,monomial i.val (x i)

theorem dworkSectionVector_coeff (T : Finset (J →₀ ℕ)) (x : T → K) (w : J →₀ ℕ) :
    coeff w (dworkSectionVector T x)=if h : w∈T then x ⟨w,h⟩ else 0 := by
  classical
  simp only [dworkSectionVector,map_sum,coeff_monomial]
  split_ifs with h
  · rw [sum_eq_single (⟨w,h⟩ : T)]
    · simp
    · intro b _ ne
      exact ite_eq_right (fun eqn ↦ ne (Subtype.ext eqn.symm))
    · simp
  · apply sum_eq_zero
    intro i _
    exact ite_eq_right (fun eqn : w=i.val ↦ h (eqn.symm ▸ i.property))

theorem dworkFrobenius_sectionVector (q : ℕ) (G : MvPowerSeries J K) (T : Finset (J →₀ ℕ))
    (x : T → K) (i : T) :
    coeff i.val (dworkFrobenius q G (dworkSectionVector T x))=
      ∑ j : T,dworkFiniteMatrix q G T i j*x j := by
  classical
  simp only [dworkFrobenius,coeff_dworkExtract,dworkSectionVector,mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  simp [coeff_mul_monomial,dworkFiniteMatrix,dworkMatrixEntry,ite_mul]

def dworkSectionIterate (q : ℕ) (G H : MvPowerSeries J K) (T : Finset (J →₀ ℕ)) (m : ℕ) :=
  dworkSectionVector T (((dworkFiniteMatrix q G T)^m).mulVec (fun j ↦ coeff j.val H))

theorem dworkSectionIterate_stabilizes (q : ℕ) (G H : MvPowerSeries J K) (m : ℕ) (w : J →₀ ℕ) :
    ∀ᶠ T in atTop,coeff w (dworkSectionIterate q G H T m)=coeff w ((dworkFrobenius q G)^[m] H) := by
  classical
  induction m generalizing w with
  | zero =>
    filter_upwards [eventually_finset_mem_atTop w] with T hw
    simp [dworkSectionIterate,dworkSectionVector_coeff,hw]
  | succ m ih =>
    have all := (eventually_all_finset (antidiagonal (q • w))).mpr (fun a _ ↦ ih a.2)
    filter_upwards [eventually_finset_mem_atTop w,all] with T hw eqn
    let i : T := ⟨w,hw⟩
    let M := dworkFiniteMatrix q G T
    let x : T → K := (M^m).mulVec (fun j ↦ coeff j.val H)
    rw [dworkSectionIterate,dworkSectionVector_coeff,dite_eq_left hw,pow_succ',←Matrix.mulVec_mulVec]
    change (∑ j : T,M i j*x j)=_
    rw [←dworkFrobenius_sectionVector q G T x i,Function.iterate_succ_apply']
    simp only [dworkFrobenius,coeff_dworkExtract,coeff_mul]
    apply sum_congr rfl
    intro a ha
    exact congrArg (coeff a.1 G*·) (eqn a ha)

theorem dworkSectionIterate_basis (q : ℕ) (G : MvPowerSeries J K) (T : Finset (J →₀ ℕ)) (m : ℕ)
    (w : J →₀ ℕ) :
    coeff w (dworkSectionIterate q G (monomial w 1) T m)=
      if h : w∈T then (dworkFiniteMatrix q G T^m) ⟨w,h⟩ ⟨w,h⟩ else 0 := by
  classical
  rw [dworkSectionIterate,dworkSectionVector_coeff]
  split_ifs with h
  · simp only [Matrix.mulVec, dotProduct,coeff_monomial,mul_ite,mul_one,mul_zero]
    rw [sum_eq_single (⟨w,h⟩ : T)]
    · simp
    · intro b _ ne
      exact ite_eq_right (fun eqn ↦ ne (Subtype.ext eqn))
    · simp
  · rfl

end DimensionGrowth.BettiPhaseGraph
