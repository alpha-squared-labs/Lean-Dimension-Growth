/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPadeMatrix
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic

/-! Integral coefficients give integral Padé determinants. Exponential
growth at the archimedean embeddings bounds the determinants by A^(n²). -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

theorem dworkPadeDet_map {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (F : PowerSeries K) (n : ℕ) : φ (dworkPadeDet F n)=dworkPadeDet (PowerSeries.map φ F) n := by
  rw [dworkPadeDet,φ.map_det,dworkPadeDet]
  congr 1
  ext i j
  change φ (coeff i.val (dworkPadeColumn 1 F n j))=coeff i.val (dworkPadeColumn 1 (PowerSeries.map φ F) n j)
  unfold dworkPadeColumn
  cases finSumFinEquiv.symm j <;> simp [coeff_mul_X_pow',apply_ite φ,coeff_one]

theorem dworkPadeDet_integral {K : Type} [Field K] [CharZero K] (F : PowerSeries K)
    (h : ∀ i,IsIntegral ℤ (coeff i F)) (n : ℕ) : IsIntegral ℤ (dworkPadeDet F n) := by
  let O := integralClosure ℤ K
  let G : PowerSeries O := PowerSeries.mk (fun i ↦ ⟨coeff i F,h i⟩)
  have eqn : PowerSeries.map O.val.toRingHom G=F := by ext i; simp [G]
  rw [←eqn,←dworkPadeDet_map]
  exact (dworkPadeDet G n).property

theorem dworkPadeDet_archimedean {K : Type} [NormedField K] (F : PowerSeries K) {C : ℝ}
    (large : 1≤C) (bound : ∀ i,‖coeff i F‖≤C^i) (n : ℕ) : ‖dworkPadeDet F n‖≤((2*C)^4)^(n*n) := by
  let m := n+n
  let v := IsAbsoluteValue.toAbsoluteValue (‖·‖ : K → ℝ)
  have cp : 0≤C := zero_le_one.trans large
  have entry (i j : Fin m) : v (dworkPadeMatrix 1 F n i j)≤C^m := by
    change ‖coeff i.val (dworkPadeColumn 1 F n j)‖≤C^m
    unfold dworkPadeColumn
    cases finSumFinEquiv.symm j with
    | inl k =>
      simp only [Sum.elim_inl,one_mul,coeff_X_pow]
      split_ifs
      · simpa using one_le_pow₀ large (n:=m)
      · simpa using pow_nonneg cp m
    | inr k =>
      simp only [Sum.elim_inr,coeff_mul_X_pow']
      split_ifs
      · exact (bound _).trans (pow_le_pow_right₀ large ((Nat.sub_le ..).trans i.isLt.le))
      · simpa using pow_nonneg cp m
  have det := Matrix.det_le (abv:=v) entry
  change ‖dworkPadeDet F n‖≤(Fintype.card (Fin m)).factorial • (C^m)^(Fintype.card (Fin m)) at det
  simp only [Fintype.card_fin,nsmul_eq_mul,←pow_mul] at det
  have factorial : m.factorial≤(2:ℕ)^(m*m) := by
    rw [pow_mul]
    exact m.factorial_le_pow.trans (Nat.pow_le_pow_left m.lt_two_pow_self.le m)
  calc
    _ ≤ _ := det
    _ ≤ (2:ℝ)^(m*m)*C^(m*m) := mul_le_mul_of_nonneg_right (by exact_mod_cast factorial) (pow_nonneg cp _)
    _ = _ := by rw [←mul_pow,←pow_mul,show m*m=4*(n*n) by dsimp [m]; ring]

end DimensionGrowth.BettiPhaseGraph
