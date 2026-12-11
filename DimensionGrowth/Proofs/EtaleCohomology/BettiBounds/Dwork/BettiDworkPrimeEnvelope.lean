/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkLatticeGaussBound
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPrimeSteps
import Mathlib.Tactic

/-! The uniform one-step envelope on exterior powers, with the radius
chosen from the exact norm of the Artin–Hasse splitting parameter. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

def dworkPrimeRadius (p D : ℕ) := Real.exp (-Real.log p/((p-1:ℕ)*D))

theorem dworkPrimeRadius_lt {p D : ℕ} (hp : 1<p) (hd : 0<D) : dworkPrimeRadius p D<1 := by
  apply Real.exp_lt_one_iff.mpr
  have log := Real.log_pos (show 1<(p:ℝ) by exact_mod_cast hp)
  have h : 0<p-1 := by omega
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr log) (by positivity)

theorem dworkPrimeRadius_parameter {p D : ℕ} [Fact p.Prime] (hd : 0<D) (γ : PadicComplex p)
    (norm : ‖γ‖^(p-1)=(p:ℝ)⁻¹) : ‖γ‖=(dworkPrimeRadius p D)^D := by
  have hp := (Fact.out : p.Prime).one_lt
  have hp' : 0<p-1 := by omega
  apply (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (Real.exp_pos _).le _) (by omega : p-1≠0)).mp
  rw [norm,←Real.exp_natCast_mul,←Real.exp_natCast_mul,
    show (↑(p-1:ℕ):ℝ)*((D:ℝ)*(-Real.log p/((p-1:ℕ)*D)))= -Real.log p by field_simp]
  rw [Real.exp_neg,Real.exp_log (by exact_mod_cast (Fact.out : p.Prime).pos)]

theorem dworkPrimeEnvelope_rows {p D : ℕ} (hp : 1<p) (hd : 0<D)
    {I J : Type} [Fintype I] [Fintype J] (r : I → J →₀ ℕ) (inj : Function.Injective r) (x : ℝ) :
    (dworkPrimeRadius p D)^((p-1)*∑ i,dworkWeight (r i))*Real.exp (Real.log p*x)^Fintype.card I≤
      Real.exp (Real.log p*(dworkSimplexMass (Fintype.card J) (D*x)/D)) := by
  classical
  let e : I ↪ (J →₀ ℕ) := ⟨r,inj⟩
  let s := univ.map e
  have card : s.card=Fintype.card I := by simp [s]
  have W : dworkMinorWeight s=∑ i,dworkWeight (r i) := by simp [s,e,dworkMinorWeight]
  have h := dworkLattice_mass s (D*x)
  rw [card,W] at h
  have pp : 0<p-1 := by omega
  have lp : 0<Real.log p := Real.log_pos (by exact_mod_cast hp)
  let w := ∑ i,dworkWeight (r i)
  change (dworkPrimeRadius p D)^((p-1)*w)*_≤_
  rw [dworkPrimeRadius,←Real.exp_natCast_mul,←Real.exp_natCast_mul,←Real.exp_add,Real.exp_le_exp]
  push_cast only [Nat.cast_mul]
  calc
    _ = (Real.log p/D)*((Fintype.card I:ℝ)*(D*x)-w) := by field_simp; ring
    _ ≤ (Real.log p/D)*dworkSimplexMass (Fintype.card J) (D*x) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end DimensionGrowth.BettiPhaseGraph
